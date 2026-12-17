import RectCutRank.Proof.Uniform.Data

namespace Proof.Uniform

theorem grid4 : (grid 4 && edges 4) = true := by
  decide +kernel

end Proof.Uniform
