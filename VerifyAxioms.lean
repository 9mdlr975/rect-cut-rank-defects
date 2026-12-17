import RectCutRank
import Lean

/-!
# Dependency audit

Inspect every theorem and definition in the library, including private helpers.
Emit one entry per public theorem in each proof module. The verification script
compares this inventory with the individual reports below, retaining repeated
equation lemmas that occur in more than one module.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut proofs := 0
  let mut specs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RectCutRank).isPrefixOf mod then
      IO.println s!"module {mod}"
      let inProof := (`RectCutRank.Proof).isPrefixOf mod
      for name in data.constNames do
        let some info := env.find? name | throwError "Missing declaration {name}"
        if info.isTheorem || info.isDefinition then
          let deps ← Lean.collectAxioms name
          unless deps.all (allowed.contains ·) do
            throwError "Unexpected dependencies for {name}: {deps}"
          if inProof then
            proofs := proofs + 1
            if info.isTheorem && !name.isInternal && !isPrivateName name then
              IO.println s!"theorem {name}"
          else
            specs := specs + 1
  IO.println s!"Inventory checked {proofs} proof declarations and {specs} other library declarations."

-- RectCutRank.Proof.Ranks
#print axioms Proof.Ranks.wireRanks
#print axioms Proof.Ranks.face
#print axioms Proof.Ranks.fits
#print axioms Spec.wireTensor.eq_1
#print axioms Proof.Ranks.pairs
#print axioms Proof.Ranks.crossing
#print axioms Proof.Ranks.tensorRank
#print axioms Proof.Ranks.blocks
#print axioms Proof.Ranks.combineRanks
#print axioms Proof.Ranks.three
#print axioms Proof.Ranks.high
#print axioms Proof.Ranks.singles
#print axioms Proof.Ranks.rotatedRanks
#print axioms Proof.Ranks.measure
#print axioms Proof.Ranks.trim
#print axioms Spec.oneCut.eq_1
#print axioms Proof.Ranks.second
#print axioms Proof.Ranks.addCuts
#print axioms Proof.Ranks.low
#print axioms Spec.cubeMatrix.eq_1
#print axioms Proof.Ranks.positive
#print axioms Proof.Ranks.expProfile
#print axioms Proof.Ranks.productRule
#print axioms Proof.Ranks.wire
#print axioms Proof.Ranks.tri
#print axioms Proof.Ranks.project
#print axioms Proof.Ranks.opposite
#print axioms Proof.Ranks.factor
#print axioms Proof.Ranks.rankPos
#print axioms Proof.Ranks.retain
#print axioms Proof.Ranks.first
#print axioms Proof.Ranks.twice
#print axioms Spec.twoCut.eq_1
#print axioms Proof.Ranks.general
#print axioms Proof.Ranks.rotated
#print axioms Spec.turnArray.eq_1

-- RectCutRank.Proof.Binary.Data
#print axioms Proof.Binary.shape_inj
#print axioms Proof.Binary.tuple_shape
#print axioms Proof.Binary.catalogue_iff
#print axioms Proof.Binary.gap_eq
#print axioms Proof.Binary.combine_eq
#print axioms Proof.Binary.shape_tuple
#print axioms Proof.Binary.map_catalogue
#print axioms Proof.Binary.shape_add

-- RectCutRank.Proof.Uniform.Arrays
#print axioms Proof.Uniform.excess_eq
#print axioms Proof.Uniform.spectral_eq
#print axioms Spec.tupleLogProfile.eq_1
#print axioms Proof.Uniform.prices
#print axioms Proof.Uniform.shape_fits
#print axioms Proof.Uniform.price_eq
#print axioms Proof.Uniform.realize_family
#print axioms Proof.Uniform.balanced_iff
#print axioms Spec.weightedSquareProfile.eq_1
#print axioms Spec.squareFullVertTuple.eq_1
#print axioms Proof.Uniform.realize
#print axioms Spec.squareFullHorizTuple.eq_1

-- RectCutRank.Proof.Uniform.Grid2
#print axioms Proof.Uniform.grid2

-- RectCutRank.Proof.Uniform.Grid3
#print axioms Proof.Uniform.grid3

-- RectCutRank.Proof.Uniform.Grid4
#print axioms Proof.Uniform.grid4

-- RectCutRank.Proof.Uniform.Grid5
#print axioms Proof.Uniform.grid5

-- RectCutRank.Proof.Uniform.Support
#print axioms Proof.Uniform.S.eq_1
#print axioms Proof.Uniform.B.eq_1
#print axioms Proof.Uniform.price.eq_1
#print axioms Proof.Uniform.bill.eq_1
#print axioms Proof.Uniform.support
#print axioms Proof.Uniform.rate.eq_1
#print axioms Proof.Uniform.A.eq_1
#print axioms Proof.Uniform.test.eq_1
#print axioms Proof.Uniform.Q.eq_1
#print axioms Proof.Uniform.P.eq_1
#print axioms Proof.Uniform.U.eq_1

-- RectCutRank.Proof.Uniform.Small
#print axioms Proof.Uniform.small_optimum
#print axioms Proof.Uniform.total.eq_1
#print axioms Proof.Uniform.spectral.eq_1
#print axioms Proof.Uniform.excess.eq_1
#print axioms Proof.Uniform.pack.eq_1

-- RectCutRank.Proof.Uniform.Reversal
#print axioms Proof.Uniform.side₀.eq_1
#print axioms Proof.Uniform.total.eq_1
#print axioms Proof.Uniform.cap.eq_1
#print axioms Proof.Uniform.B.eq_1
#print axioms Proof.Uniform.wires.eq_1
#print axioms Proof.Uniform.price.eq_1
#print axioms Proof.Uniform.reversal
#print axioms Proof.Uniform.rate.eq_1
#print axioms Proof.Uniform.spectral.eq_1
#print axioms Proof.Uniform.A.eq_1
#print axioms Proof.Uniform.Q.eq_1
#print axioms Proof.Uniform.side₁.eq_1
#print axioms Proof.Uniform.P.eq_1
#print axioms Proof.Uniform.radius.eq_1

-- RectCutRank.Proof.EvenSquare
#print axioms Proof.EvenSquareDimensionSixTransition

-- RectCutRank.Proof.Binary.Rows
#print axioms Proof.Binary.all_rows

-- RectCutRank.Proof.Binary.Cells1
#print axioms Proof.Binary.Diagram.Switch.check1

-- RectCutRank.Proof.Binary.Cells2
#print axioms Proof.Binary.Diagram.Switch.check2

-- RectCutRank.Proof.Binary.Cells3
#print axioms Proof.Binary.Diagram.Switch.check3

-- RectCutRank.Proof.Binary.Phases
#print axioms Proof.Binary.Diagram.Switch.same.eq_1
#print axioms Proof.Binary.Diagram.Switch.stable.eq_1
#print axioms Proof.Binary.Diagram.siteProd.eq_1
#print axioms Proof.Binary.Diagram.horizontal.eq_1
#print axioms Proof.Binary.Diagram.atNode.eq_1
#print axioms Proof.Binary.Diagram.value.eq_1
#print axioms Proof.Binary.Diagram.Switch.phases
#print axioms Proof.Binary.Diagram.Switch.base.eq_1
#print axioms Proof.Binary.Diagram.Switch.beats.eq_1
#print axioms Proof.Binary.Diagram.vertical.eq_1
#print axioms Proof.Binary.Diagram.Switch.check.eq_1
#print axioms Proof.Binary.Diagram.Switch.above.eq_1

-- RectCutRank.Proof.Binary.Box1
#print axioms Proof.Binary.box1

-- RectCutRank.Proof.Binary.Box2
#print axioms Proof.Binary.box2

-- RectCutRank.Proof.Binary.Pivots
#print axioms Proof.Binary.check
#print axioms Proof.Binary.profileOf

-- RectCutRank.Proof.Binary.Masks1
#print axioms Proof.Binary.at112212
#print axioms Proof.Binary.at122121
#print axioms Proof.Binary.at121222
#print axioms Proof.Binary.at111111

-- RectCutRank.Proof.Binary.Masks2
#print axioms Proof.Binary.at212222
#print axioms Proof.Binary.at122222
#print axioms Proof.Binary.at211221
#print axioms Proof.Binary.at212122

-- RectCutRank.Proof.Binary.Masks3
#print axioms Proof.Binary.at221112
#print axioms Proof.Binary.at222214
#print axioms Proof.Binary.at221222
#print axioms Proof.Binary.at222122

-- RectCutRank.Proof.Binary.Masks4
#print axioms Proof.Binary.at222224
#print axioms Proof.Binary.at222232
#print axioms Proof.Binary.at222223
#print axioms Proof.Binary.at222222

-- RectCutRank.Proof.Binary.Masks5
#print axioms Proof.Binary.at222234
#print axioms Proof.Binary.at222242
#print axioms Proof.Binary.at222241
#print axioms Proof.Binary.at222233

-- RectCutRank.Proof.Binary.Masks6
#print axioms Proof.Binary.at222244
#print axioms Proof.Binary.at222243

-- RectCutRank.Proof.Binary.Catalogue
#print axioms Proof.Binary.catalogue_fits
#print axioms Proof.Binary.passes.eq_1
#print axioms Proof.Binary.nodup
#print axioms Proof.Binary.masks
#print axioms Proof.Binary.listed
#print axioms Proof.Binary.covered.eq_1
#print axioms Proof.Binary.catalogue.eq_1
#print axioms Proof.Binary.realize_tuple
#print axioms Proof.Binary.realize

-- RectCutRank.Proof.Binary.Envelope1
#print axioms Proof.Binary.Diagram.Envelope.scan1

-- RectCutRank.Proof.Binary.Envelope2
#print axioms Proof.Binary.Diagram.Envelope.scan2

-- RectCutRank.Proof.Binary.Envelope3
#print axioms Proof.Binary.Diagram.Envelope.scan3

-- RectCutRank.Proof.Binary.Envelope4
#print axioms Proof.Binary.Diagram.Envelope.scan4

-- RectCutRank.Proof.Binary.Envelope
#print axioms Proof.Binary.Diagram.Envelope.envelope
#print axioms Proof.Binary.Diagram.siteProd.eq_1
#print axioms Proof.Binary.Diagram.Envelope.audit.eq_1
#print axioms Proof.Binary.Diagram.Envelope.one.eq_1
#print axioms Proof.Binary.Diagram.horizontal.eq_1
#print axioms Proof.Binary.Diagram.atNode.eq_1
#print axioms Proof.Binary.Diagram.Envelope.twoThirds.eq_1
#print axioms Proof.Binary.Diagram.Envelope.zero.eq_1
#print axioms Proof.Binary.Diagram.Envelope.sameBranch.eq_1
#print axioms Proof.Binary.Diagram.Envelope.related.eq_1
#print axioms Proof.Binary.Diagram.Envelope.top.eq_1
#print axioms Proof.Binary.Diagram.Envelope.wins.eq_1
#print axioms Proof.Binary.Diagram.Envelope.tenNinths.eq_1
#print axioms Proof.Binary.Diagram.vertical.eq_1
#print axioms Proof.Binary.Diagram.Envelope.curve.eq_1
#print axioms Proof.Binary.Diagram.Envelope.fiveSixths.eq_1

-- RectCutRank.Proof.Binary.Coordinate
#print axioms Proof.Binary.Diagram.onto
#print axioms Proof.Binary.Diagram.coord_anti
#print axioms Proof.Binary.Diagram.anti
#print axioms Proof.Binary.Diagram.coord_onto
#print axioms Proof.Binary.Diagram.gap.eq_1
#print axioms Proof.Binary.Diagram.coord_eq
#print axioms Proof.Binary.Diagram.coord_forward
#print axioms Proof.Binary.Diagram.algebra
#print axioms Proof.Binary.Diagram.forward

-- RectCutRank.Proof.Binary.Finalists
#print axioms Proof.Binary.Diagram.member
#print axioms Proof.Binary.Diagram.related_iff
#print axioms Proof.Binary.Diagram.envelope_arrays
#print axioms Proof.Binary.Diagram.pairOf.eq_1
#print axioms Spec.tupleMaxGap.eq_1
#print axioms Proof.Binary.Diagram.cost.eq_1
#print axioms Proof.Binary.Diagram.scaled
#print axioms Proof.Binary.Diagram.price_eq
#print axioms Proof.Binary.Diagram.finalists.eq_1
#print axioms Proof.Binary.Diagram.finalist
#print axioms Proof.Binary.Diagram.witnesses
#print axioms Proof.Binary.Diagram.index_of
#print axioms Proof.Binary.Diagram.array_gap
#print axioms Proof.Binary.Diagram.entry_inj

-- RectCutRank.Proof.Binary.Crossings
#print axioms Proof.Binary.Diagram.crossing
#print axioms Proof.Binary.Diagram.Win.lift
#print axioms Proof.Binary.Diagram.Tie.lift
#print axioms Proof.Binary.Diagram.stable

-- RectCutRank.Proof.Binary.Sequence
#print axioms Proof.Binary.Diagram.sequence

-- RectCutRank.Proof.BinaryTransitions
#print axioms Proof.BinarySevenTransitions

-- RectCutRank.Proof.Binary.Duel1
#print axioms Proof.Binary.Duel.audit1

-- RectCutRank.Proof.Binary.Duel2
#print axioms Proof.Binary.Duel.audit2

-- RectCutRank.Proof.Binary.Duel3
#print axioms Proof.Binary.Duel.audit3

-- RectCutRank.Proof.Binary.Duel4
#print axioms Proof.Binary.Duel.audit4

-- RectCutRank.Proof.Binary.Separation
#print axioms Proof.Binary.Duel.geometric.eq_1
#print axioms Proof.Binary.Duel.gap.eq_1
#print axioms Proof.Binary.Duel.score.eq_1
#print axioms Proof.Binary.Duel.paired.eq_1
#print axioms Proof.Binary.Duel.audit.eq_1
#print axioms Proof.Binary.Duel.separation
#print axioms Proof.Binary.Duel.volume.eq_1

-- RectCutRank.Proof.BinaryDuel
#print axioms Proof.FourThirdsBinaryDuel
#print axioms Proof.Binary.Duel.defects
#print axioms Spec.UnorderedRankPair.eq_1
#print axioms Proof.Binary.Duel.spectral
#print axioms Proof.Binary.Duel.geometric_price
#print axioms Proof.Binary.Duel.runner_up
#print axioms Proof.Binary.Duel.pair

-- RectCutRank.Proof.Transition
#print axioms Proof.DiscontinuousOptimizerFourThirds
#print axioms Spec.lens.eq_1

-- RectCutRank.Proof.Asymptotics
#print axioms Proof.RectangleSpectralAsymptotics
#print axioms Spec.lens.eq_1

-- RectCutRank.Proof.Profiles
#print axioms Spec.aspectTwoHalfTupleTop.eq_1
#print axioms Proof.Ranks.identify
#print axioms Spec.aspectTwoFullTuple.eq_1
#print axioms Proof.Ranks.ordered
#print axioms Spec.E_2_array.eq_1
#print axioms Spec.E_2.eq_1
#print axioms Spec.aspectTwoHalfTupleBot.eq_1
#print axioms Proof.Aspect.row.eq_1
#print axioms Spec.stackPair.eq_1
#print axioms Proof.Ranks.stacked
#print axioms Proof.Aspect.other.eq_1
#print axioms Spec.logProfile.eq_1
#print axioms Proof.Ranks.logCuts

-- RectCutRank.Proof.Localization
#print axioms Spec.E_2.eq_1
#print axioms Proof.Aspect.tilt.eq_1
#print axioms Spec.softplus.eq_1
#print axioms Spec.stackPair.eq_1
#print axioms Proof.Aspect.localize
#print axioms Proof.Aspect.plus.eq_1
#print axioms Proof.Aspect.total.eq_1
#print axioms Proof.Aspect.C.eq_1
#print axioms Proof.Aspect.value.eq_1

-- RectCutRank.Proof.IntegerWinner
#print axioms Spec.softplus.eq_1
#print axioms Proof.Aspect.row.eq_1
#print axioms Proof.Aspect.logs.eq_1
#print axioms Proof.Aspect.other.eq_1
#print axioms Proof.Aspect.pin
#print axioms Proof.Aspect.value.eq_1

-- RectCutRank.Proof.Stretch
#print axioms Proof.Aspect.pinShort
#print axioms Proof.AspectTwoTensorOptimum
#print axioms Proof.Aspect.screenShort
#print axioms Spec.RectRealFaceRelaxation.eq_1
#print axioms Spec.Face.eq_1
#print axioms Spec.Sites.eq_1
#print axioms Proof.AspectTwoLogFifty

-- RectCutRank.Proof.Edges
#print axioms Proof.Square.Sharp.add
#print axioms Proof.Square.Sharp.scale
#print axioms Spec.squareD.eq_1
#print axioms Proof.Square.Sharp.left
#print axioms Proof.Square.edges
#print axioms Proof.Square.Sharp.map
#print axioms Spec.squareM.eq_1
#print axioms Spec.squareEta.eq_1
#print axioms Spec.squareZ.eq_1
#print axioms Proof.Square.Sharp.strict
#print axioms Proof.Square.Sharp.mul

-- RectCutRank.Proof.Support
#print axioms Proof.Square.Corner.eq_1
#print axioms Proof.Square.support
#print axioms Proof.Square.Bit.eq_1
#print axioms Proof.Square.Plane.eq_1

-- RectCutRank.Proof.Contacts
#print axioms Proof.Square.pattern.eq_1
#print axioms Proof.Square.ranked
#print axioms Proof.Square.profile.eq_1
#print axioms Spec.squarePrice.eq_1
#print axioms Proof.Square.fromCorner
#print axioms Proof.Square.block_bound
#print axioms Proof.Square.pattern_exp
#print axioms Proof.Square.functional.eq_1
#print axioms Spec.squareRate.eq_1
#print axioms Proof.Square.realize
#print axioms Proof.Square.contact_eq

-- RectCutRank.Proof.Tangent
#print axioms Proof.Square.ratio
#print axioms Spec.squareY.eq_1
#print axioms Proof.Square.attain
#print axioms Proof.Square.totals.eq_1
#print axioms Proof.Square.balanced_eq
#print axioms Proof.Square.etaPos
#print axioms Proof.Square.xyPos
#print axioms Proof.Square.mass.eq_1
#print axioms Proof.Square.weighted
#print axioms Proof.Square.total_pos
#print axioms Proof.Square.mass_pos
#print axioms Proof.Square.distribute
#print axioms Proof.Square.tangent_bound
#print axioms Proof.Square.law
#print axioms Proof.Square.dPos
#print axioms Proof.Square.xMul

-- RectCutRank.Proof.Balance
#print axioms Proof.Square.mix.eq_1
#print axioms Proof.Square.balance_iff
#print axioms Proof.Square.margins
#print axioms Proof.Square.matching.eq_1
#print axioms Proof.Square.Balanced.eq_1

-- RectCutRank.Proof.Independence
#print axioms Proof.Square.split_sum
#print axioms Proof.Square.independence
#print axioms Proof.Square.irrational

-- RectCutRank.Proof.Counting
#print axioms Proof.Square.weights.eq_1
#print axioms Proof.Square.fiber.eq_1
#print axioms Proof.Square.minimum
#print axioms Proof.Square.group

-- RectCutRank.Proof.Witnesses
#print axioms Proof.Square.four
#print axioms Proof.Square.six

-- RectCutRank.Proof.WeightedSquare
#print axioms Proof.WeightedSquareMinBlocksAndRationalExclusion
#print axioms Proof.Square.strict_below_six_two_weights
#print axioms Proof.Square.strict_below_four

-- RectCutRank.Proof.Stretch23.Lens
#print axioms Proof.Aspect.sig.eq_1
#print axioms Proof.Cutoff.sumWeights
#print axioms Proof.Cutoff.sig_zero
#print axioms Proof.Cutoff.lens_tangent
#print axioms Proof.Cutoff.lens_mono
#print axioms Spec.softplus.eq_1
#print axioms Proof.Cutoff.Sq
#print axioms Proof.Cutoff.lens_neg
#print axioms Proof.Cutoff.lens_step
#print axioms Proof.Cutoff.slope
#print axioms Proof.Cutoff.tangent
#print axioms Proof.Cutoff.sig_le
#print axioms Proof.Cutoff.lens_nonneg
#print axioms Proof.Cutoff.sig_bound
#print axioms Proof.Cutoff.lens_scale
#print axioms Proof.Cutoff.Spos
#print axioms Proof.Cutoff.soft_deriv
#print axioms Proof.Cutoff.sig_ge
#print axioms Proof.Cutoff.qpos
#print axioms Proof.Cutoff.sig_mono
#print axioms Proof.Cutoff.upper
#print axioms Proof.Cutoff.chord
#print axioms Proof.Cutoff.spos
#print axioms Proof.Cutoff.combine_sites
#print axioms Proof.Cutoff.lens_abs
#print axioms Proof.Cutoff.lens_formula
#print axioms Proof.Cutoff.ppos
#print axioms Proof.Cutoff.lens_zero
#print axioms Proof.Cutoff.Sp
#print axioms Proof.Cutoff.qlo
#print axioms Proof.Cutoff.sig_pos
#print axioms Proof.Cutoff.qhi
#print axioms Spec.lens.eq_1

-- RectCutRank.Proof.Stretch23.Sites
#print axioms Proof.Cutoff.S.eq_1
#print axioms Proof.Cutoff.drift.eq_1
#print axioms Proof.Cutoff.band_cost
#print axioms Proof.Aspect.tilt.eq_1
#print axioms Proof.Cutoff.tilt_eq
#print axioms Proof.Cutoff.band_bounds
#print axioms Proof.Aspect.row.eq_1
#print axioms Proof.Cutoff.full_profiles
#print axioms Proof.Cutoff.paired_sites
#print axioms Proof.Aspect.total.eq_1
#print axioms Proof.Aspect.other.eq_1
#print axioms Proof.Cutoff.reverse_axes
#print axioms Proof.Aspect.C.eq_1
#print axioms Proof.Cutoff.radius_sites

-- RectCutRank.Proof.Stretch23.Bounds
#print axioms Proof.Cutoff.crossover_logs
#print axioms Proof.Cutoff.exp_three
#print axioms Proof.Cutoff.log_two
#print axioms Proof.Cutoff.entropy_logs
#print axioms Proof.Cutoff.sig_two
#print axioms Proof.Cutoff.cube_exp
#print axioms Proof.Cutoff.log23_three
#print axioms Proof.Cutoff.log3_two
#print axioms Proof.Cutoff.exp_two
#print axioms Proof.Cutoff.log23_lens

-- RectCutRank.Proof.Stretch23.Reverse
#print axioms Proof.Cutoff.reverse_cost

-- RectCutRank.Proof.Stretch23.Wire
#print axioms Proof.Cutoff.three_loses
#print axioms Proof.Cutoff.three_delta
#print axioms Proof.Cutoff.row_flip
#print axioms Proof.Cutoff.wire_formula
#print axioms Proof.Cutoff.ratios
#print axioms Proof.Cutoff.wire_delta
#print axioms Proof.Cutoff.wire_center
#print axioms Proof.Cutoff.wire_zero
#print axioms Proof.Cutoff.row_value

-- RectCutRank.Proof.Stretch23.Projection
#print axioms Proof.Cutoff.reverse_bound
#print axioms Proof.Cutoff.centered
#print axioms Proof.Cutoff.short_bound
#print axioms Proof.Cutoff.projection
#print axioms Proof.Cutoff.moment.eq_1

-- RectCutRank.Proof.Stretch23.Increase
#print axioms Proof.Cutoff.rise
#print axioms Proof.Cutoff.gain_slope
#print axioms Proof.Cutoff.left_wire
#print axioms Proof.Cutoff.real_margin
#print axioms Proof.Cutoff.large_rise
#print axioms Proof.Cutoff.small_rise

-- RectCutRank.Proof.Stretch23.Decrease
#print axioms Proof.Cutoff.right_wire

-- RectCutRank.Proof.Stretch23.Peak
#print axioms Proof.Cutoff.peak_slope
#print axioms Proof.Cutoff.peak
#print axioms Proof.Cutoff.peak_cost

-- RectCutRank.Proof.Stretch23.Locate
#print axioms Proof.Cutoff.unit_of_small
#print axioms Proof.Cutoff.two_or_more
#print axioms Proof.Cutoff.locate

-- RectCutRank.Proof.Stretch23.Extend
#print axioms Proof.Cutoff.spread
#print axioms Proof.Cutoff.chart_rigid
#print axioms Proof.Cutoff.extend_three
#print axioms Proof.Cutoff.extend_full

-- RectCutRank.Proof.Stretch23.Classification
#print axioms Proof.Cutoff.winner_value
#print axioms Spec.RectRealFaceRelaxation.eq_1
#print axioms Proof.Cutoff.orient
#print axioms Proof.Cutoff.relaxed
#print axioms Proof.Cutoff.solve
#print axioms Proof.Cutoff.classify
#print axioms Spec.Face.eq_1
#print axioms Spec.Sites.eq_1

-- RectCutRank.Proof.Stretch23.Binary
#print axioms Proof.Cutoff.solve_binary

-- RectCutRank.Proof.Stretch23.Sharpness
#print axioms Proof.Cutoff.three_wins

-- RectCutRank.Proof.AspectTwo
#print axioms RectCutRank.AspectTwo.aspectTwo_counterexample_iff_ge_2
#print axioms RectCutRank.AspectTwo.aspectTwo_below_23_from_3
#print axioms Spec.UnorderedRankPair.eq_1
#print axioms RectCutRank.AspectTwo.aspectTwo_sharp_cutoff_23
#print axioms RectCutRank.AspectTwo.aspectTwo_sharp_cutoff_all_d_ge_2
#print axioms RectCutRank.AspectTwo.aspectTwo_wire_value
#print axioms RectCutRank.AspectTwo.aspectTwo_binary
#print axioms Spec.AspectTwoWinningOrdered.eq_1
#print axioms RectCutRank.AspectTwo.aspectTwo_cutoff_iff_ge_2

-- RectCutRank.Proof.Stretch23
#print axioms Proof.AspectTwoCutoffIff
#print axioms Proof.AspectTwoSharpCutoff23
#print axioms Proof.AspectTwoBelow23

-- RectCutRank.Proof.Uniform.Pair
#print axioms Spec.squarePrice.eq_1
#print axioms Spec.squareEvenBenchmark.eq_1
#print axioms Spec.squareSiteWeight.eq_1
#print axioms Spec.UnorderedRankPair.eq_1
#print axioms Spec.E_weighted.eq_1
#print axioms Proof.Cutoff.moment.eq_1
#print axioms Spec.weightedSquareProfile.eq_1
#print axioms Spec.squareFullVertTuple.eq_1
#print axioms Proof.SquarePair.square_two_summand_optimum
#print axioms Spec.squareRate.eq_1
#print axioms Spec.squareFullHorizTuple.eq_1
#print axioms Spec.E_uniform.eq_1
