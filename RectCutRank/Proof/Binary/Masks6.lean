import RectCutRank.Proof.Binary.Pivots

namespace Proof.Binary

open Spec
variable (K : Type) [Field K]


theorem at222243 : profile (sample K 10307) = (2,2,2,2,4,3) := by
  refine profileOf K 10307 2 2 2 2 4 3 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 10307)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 10307))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 10307)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 10307))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 10307)) 4 ![(0,1),(1,0),(1,1),(0,0)] ![(1,0),(1,1),(0,1),(0,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 10307))) 3 ![(0,1),(1,1),(0,0)] ![(1,1),(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)

theorem at222244 : profile (sample K 33825) = (2,2,2,2,4,4) := by
  refine profileOf K 33825 2 2 2 2 4 4 ?_ ?_ ?_ ?_ ?_ ?_
  · exact check K (oneCut (pattern 33825)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (pattern 33825))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (pattern 33825)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (oneCut (turnArray (turnArray (turnArray (pattern 33825))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (pattern 33825)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(0,1),(1,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)
  · exact check K (twoCut (turnArray (pattern 33825))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(0,1),(1,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide +kernel)

end Proof.Binary
