import RectCutRank.Proof.Uniform.Data

namespace Proof.Uniform

theorem grid2 : (grid 2 && edges 2) = true := by
  decide +kernel

end Proof.Uniform
