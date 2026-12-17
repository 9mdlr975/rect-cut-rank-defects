import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at122222 : profile (sample K 129) = (1,2,2,2,2,2) := by
  refine profileOf K 129 1 2 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 129)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 129))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 129)))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 129))))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 129)) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 129))) 2 ![(0,0),(1,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at211221 : profile (sample K 513) = (2,1,1,2,2,1) := by
  refine profileOf K 513 2 1 1 2 2 1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 513)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 513))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 513)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 513))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 513)) 2 ![(0,0),(1,0)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 513))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at212122 : profile (sample K 1025) = (2,1,2,1,2,2) := by
  refine profileOf K 1025 2 1 2 1 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 1025)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 1025))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 1025)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 1025))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 1025)) 2 ![(0,0),(1,0)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 1025))) 2 ![(0,0),(0,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at212222 : profile (sample K 2049) = (2,1,2,2,2,2) := by
  refine profileOf K 2049 2 1 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 2049)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 2049))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 2049)))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 2049))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 2049)) 2 ![(0,0),(1,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 2049))) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
