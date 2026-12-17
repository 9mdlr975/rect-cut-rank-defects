import RectCutRank.Proof.Binary.EnvelopeData

namespace Proof.Binary.Diagram.Envelope

theorem scan4 : (rows4.all fun x => catalogue.all fun y => audit (x,y)) = true := by
  decide +kernel

end Proof.Binary.Diagram.Envelope
