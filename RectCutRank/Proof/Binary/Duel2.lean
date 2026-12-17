import RectCutRank.Proof.Binary.Duel

namespace Proof.Binary.Duel

theorem audit2 : (rows2.all fun x => catalogue.all fun y => audit x y) = true := by
  decide +kernel

end Proof.Binary.Duel
