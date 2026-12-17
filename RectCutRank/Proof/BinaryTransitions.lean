import RectCutRank.Proof.Binary.Sequence

namespace Proof

open Spec Binary Binary.Diagram

theorem BinarySevenTransitions : Spec.BinarySevenTransitions := by
  intro K _
  exact ⟨nodup,rfl,fun _ hx => (catalogue_iff _).mp (listed hx),
    fun _ h => realize_tuple K h,witnesses K,envelope_arrays,coord_anti,
    coord_forward,coord_onto,sequence⟩

end Proof
