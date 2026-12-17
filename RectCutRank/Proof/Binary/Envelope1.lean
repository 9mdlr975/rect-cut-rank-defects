import RectCutRank.Proof.Binary.EnvelopeData

namespace Proof.Binary.Diagram.Envelope

theorem scan1 : (rows1.all fun x => catalogue.all fun y => audit (x,y)) = true := by
  decide +kernel

end Proof.Binary.Diagram.Envelope
