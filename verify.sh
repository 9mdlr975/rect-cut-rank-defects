#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/rect-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Scan the entire library, including files that the root might fail to import.
files=(RectCutRank.lean)
find RectCutRank -type f -name '*.lean' -print0 > "$tmp/files"
while IFS= read -r -d '' path; do
  files+=("$path")
done < "$tmp/files"
banned='sorry|sorryAx|admit|axiom|native_decide|maxHeartbeats|unsafe|implemented_by'
if LC_ALL=C grep -nE "(^|[^[:alnum:]_])($banned)([^[:alnum:]_]|$)" \
    "${files[@]}" VerifyAxioms.lean lakefile.toml; then
  echo 'Forbidden proof construct or option.' >&2
  exit 1
else
  status=$?
  if [[ $status != 1 ]]; then exit "$status"; fi
fi
echo 'Source scan passed. 0 sorry, 0 custom axioms, 0 native_decide, 0 maxHeartbeats overrides.'

lake build
lake env lean VerifyAxioms.lean | tee "$tmp/results"

# Match source paths to imported modules, so even a disconnected file fails.
printf '%s\n' "${files[@]}" | sed 's/\.lean$//;s|/|.|g' | LC_ALL=C sort > "$tmp/files.sorted"
awk '$1 == "module" {print $2}' "$tmp/results" | LC_ALL=C sort > "$tmp/imports.sorted"
diff -u "$tmp/files.sorted" "$tmp/imports.sorted"

# Compare multiplicities in the environment, the requests and the actual answers.
# Main results use all three standard axioms. Helpers may need a subset or none.
LC_ALL=C awk '
  function fail(msg) { print msg > "/dev/stderr"; failed = 1; exit 1 }
  NR == FNR {
    if ($1 == "#print" && $2 == "axioms") requested[$3]++
    next
  }
  $1 == "module" { modules++; next }
  $1 == "theorem" { inventory[$2]++; next }
  /^Inventory checked [0-9]+ proof declarations and [0-9]+ other library declarations\.$/ {
    summary = $0
    next
  }
  NF {
    quote = sprintf("%c", 39)
    name = substr($1, 2, length($1)-2)
    if ($1 != quote name quote || !(name in requested)) fail("Unexpected report: " $0)
    reports[name]++
    total++
    answer = substr($0, length($1)+2)
    if (answer == "depends on axioms: [propext, Classical.choice, Quot.sound]") next
    if (name ~ /^(Proof\.[^.]+|RectCutRank\.AspectTwo\.[^.]+|Proof\.SquarePair\.square_two_summand_optimum|Proof\.Square\.(four|six|strict_below_four|strict_below_six_two_weights))$/)
      fail("Unexpected headline dependencies: " $0)
    if (answer == "does not depend on any axioms") next
    if (answer !~ /^depends on axioms: \[[^]]+\]$/) fail("Malformed report: " $0)
    sub(/^depends on axioms: \[/, "", answer)
    sub(/\]$/, "", answer)
    n = split(answer, dep, /, */)
    for (i=1; i<=n; i++)
      if (dep[i] != "propext" && dep[i] != "Classical.choice" && dep[i] != "Quot.sound")
        fail("Unexpected dependency for " name ": " dep[i])
  }
  END {
    if (failed) exit 1
    for (name in inventory)
      if (inventory[name] != requested[name]) fail("Incomplete audit for " name)
    for (name in requested) {
      if (requested[name] != inventory[name] || requested[name] != reports[name])
        fail("Mismatched declaration count for " name)
      distinct++
    }
    if (!summary || modules != 86 || distinct != 393 || total != 430)
      fail("Incomplete module or declaration inventory")
    print summary
    print "PASS: " modules " modules, " distinct " distinct declarations, " total " reports, standard axioms only."
  }
' VerifyAxioms.lean "$tmp/results"
