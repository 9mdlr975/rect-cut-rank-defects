import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at222233 : profile (sample K 1057) = (2,2,2,2,3,3) := by
  refine profileOf K 1057 2 2 2 2 3 3 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 1057)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 1057))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 1057)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 1057))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 1057)) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(0,1),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 1057))) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(0,1),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222234 : profile (sample K 9283) = (2,2,2,2,3,4) := by
  refine profileOf K 9283 2 2 2 2 3 4 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 9283)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 9283))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 9283)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 9283))))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 9283)) 3 ![(0,1),(1,1),(0,0)] ![(1,0),(0,1),(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 9283))) 4 ![(0,1),(1,0),(1,1),(0,0)] ![(0,1),(1,1),(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222241 : profile (sample K 33345) = (2,2,2,2,4,1) := by
  refine profileOf K 33345 2 2 2 2 4 1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 33345)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 33345))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 33345)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 33345))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 33345)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(0,1),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 33345))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222242 : profile (sample K 10305) = (2,2,2,2,4,2) := by
  refine profileOf K 10305 2 2 2 2 4 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 10305)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 10305))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 10305)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 10305))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 10305)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(1,1),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 10305))) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
