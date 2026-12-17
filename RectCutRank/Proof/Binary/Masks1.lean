import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at111111 : profile (sample K 1) = (1,1,1,1,1,1) := by
  refine profileOf K 1 1 1 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 1)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 1))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 1)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 1))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 1)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 1))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at112212 : profile (sample K 9) = (1,1,2,2,1,2) := by
  refine profileOf K 9 1 1 2 2 1 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 9)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 9))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 9)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 9))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 9)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 9))) 2 ![(0,0),(0,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at121222 : profile (sample K 33) = (1,2,1,2,2,2) := by
  refine profileOf K 33 1 2 1 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 33)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 33))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 33)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 33))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 33)) 2 ![(0,0),(0,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 33))) 2 ![(0,0),(1,0)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at122121 : profile (sample K 65) = (1,2,2,1,2,1) := by
  refine profileOf K 65 1 2 2 1 2 1 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 65)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 65))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 65)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 65))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 65)) 2 ![(0,0),(0,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 65))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
