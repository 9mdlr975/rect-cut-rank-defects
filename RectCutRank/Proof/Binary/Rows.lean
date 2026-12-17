import RectCutRank.Proof.Binary.Data

namespace Proof.Binary

open Proof.Aspect (Shape)

/- The row partition is shared by both binary pair comparisons. -/
def rows1 := catalogue.take 6
def rows2 := (catalogue.drop 6).take 6
def rows3 := (catalogue.drop 12).take 5
def rows4 := catalogue.drop 17

theorem all_rows (p : Shape → Bool)
    (h1 : rows1.all p = true) (h2 : rows2.all p = true)
    (h3 : rows3.all p = true) (h4 : rows4.all p = true) :
    catalogue.all p = true := by
  rw [show catalogue = rows1 ++ rows2 ++ rows3 ++ rows4 from rfl]
  simp only [List.all_append,h1,h2,h3,h4,Bool.and_self]

end Proof.Binary
