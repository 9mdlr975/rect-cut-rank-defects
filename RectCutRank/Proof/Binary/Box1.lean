import RectCutRank.Proof.Binary.Data

namespace Proof.Binary

/- Fixed first singleton rank 1, with the remaining five ranks free. -/
theorem box1 : ∀ b c d : Fin 2, ∀ u v : Fin 4,
    covered (1,b.val+1,c.val+1,d.val+1,u.val+1,v.val+1) = true := by
  decide +kernel

end Proof.Binary
