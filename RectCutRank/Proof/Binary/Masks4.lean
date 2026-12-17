import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at222222 : profile (sample K 32769) = (2,2,2,2,2,2) := by
  refine profileOf K 32769 2 2 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 32769)) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 32769))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 32769)))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 32769))))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 32769)) 2 ![(0,0),(1,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 32769))) 2 ![(0,0),(1,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222223 : profile (sample K 4105) = (2,2,2,2,2,3) := by
  refine profileOf K 4105 2 2 2 2 2 3 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 4105)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 4105))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 4105)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 4105))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 4105)) 2 ![(1,1),(0,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 4105))) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(1,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222224 : profile (sample K 24585) = (2,2,2,2,2,4) := by
  refine profileOf K 24585 2 2 2 2 2 4 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 24585)) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 24585))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 24585)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 24585))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 24585)) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 24585))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(1,1),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222232 : profile (sample K 577) = (2,2,2,2,3,2) := by
  refine profileOf K 577 2 2 2 2 3 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 577)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 577))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 577)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 577))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 577)) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(1,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 577))) 2 ![(1,1),(0,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
