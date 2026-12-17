import RectCutRank.Proof.Binary.Data

namespace Proof.Binary

/- Fixed first singleton rank 2, with the remaining five ranks free. -/
theorem box2 : ∀ b c d : Fin 2, ∀ u v : Fin 4,
    covered (2,b.val+1,c.val+1,d.val+1,u.val+1,v.val+1) = true := by
  decide +kernel

end Proof.Binary
