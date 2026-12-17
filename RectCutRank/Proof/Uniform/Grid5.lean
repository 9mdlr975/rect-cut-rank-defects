import RectCutRank.Proof.Uniform.Data

namespace Proof.Uniform

theorem grid5 : (grid 5 && edges 5) = true := by
  decide +kernel

end Proof.Uniform
