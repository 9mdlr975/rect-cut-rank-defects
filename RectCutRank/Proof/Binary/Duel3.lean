import RectCutRank.Proof.Binary.Duel

namespace Proof.Binary.Duel

theorem audit3 : (rows3.all fun x => catalogue.all fun y => audit x y) = true := by
  decide +kernel

end Proof.Binary.Duel
