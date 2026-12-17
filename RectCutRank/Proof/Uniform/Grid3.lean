import RectCutRank.Proof.Uniform.Data

namespace Proof.Uniform

theorem grid3 : (grid 3 && edges 3) = true := by
  decide +kernel

end Proof.Uniform
