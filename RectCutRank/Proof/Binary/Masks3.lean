import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at221112 : profile (sample K 4097) = (2,2,1,1,1,2) := by
  refine profileOf K 4097 2 2 1 1 1 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 4097)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 4097))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 4097)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 4097))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 4097)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 4097))) 2 ![(0,0),(1,0)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at221222 : profile (sample K 8193) = (2,2,1,2,2,2) := by
  refine profileOf K 8193 2 2 1 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 8193)) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 8193))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 8193)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 8193))))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 8193)) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 8193))) 2 ![(0,0),(1,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222122 : profile (sample K 16385) = (2,2,2,1,2,2) := by
  refine profileOf K 16385 2 2 2 1 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 16385)) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 16385))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 16385)))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 16385))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 16385)) 2 ![(0,0),(1,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 16385))) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222214 : profile (sample K 36873) = (2,2,2,2,1,4) := by
  refine profileOf K 36873 2 2 2 2 1 4 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 36873)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 36873))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 36873)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 36873))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 36873)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 36873))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(0,1),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
