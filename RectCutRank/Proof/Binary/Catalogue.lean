import RectCutRank.Proof.Binary.Box1
import RectCutRank.Proof.Binary.Box2
import RectCutRank.Proof.Binary.Masks1
import RectCutRank.Proof.Binary.Masks2
import RectCutRank.Proof.Binary.Masks3
import RectCutRank.Proof.Binary.Masks4
import RectCutRank.Proof.Binary.Masks5
import RectCutRank.Proof.Binary.Masks6

namespace Proof.Binary

open Spec Ranks
open Proof.Aspect (Shape Fits)

theorem catalogue_fits : ∀ p : Shape, p ∈ catalogue ↔ Fits 2 p := by
  have test (x : Shape) : passes x = true ↔ Fits 2 x := by
    rcases x with ⟨a,b,c,d,u,v⟩
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq,Fits,and_assoc]
  have lift (x : Shape) : covered x = true → Fits 2 x → x ∈ catalogue := by
    intro h f
    simpa [covered,(test x).mpr f] using h
  rintro ⟨a,b,c,d,u,v⟩
  constructor
  · intro member
    have validate : catalogue.all passes = true := by decide
    exact (test _).mp (List.all_eq_true.mp validate _ member)
  · intro h
    have finiteCheck : ∀ a b c d : Fin 2, ∀ u v : Fin 4,
        covered (a.val+1,b.val+1,c.val+1,d.val+1,u.val+1,v.val+1) = true := by
      intro a
      fin_cases a
      · exact box1
      · exact box2
    have ⟨pa,pb,pc,pd,sa,sb,sc,sd,i,_,j,_⟩ := h
    have up : 0 < u := Nat.pos_of_ne_zero fun e => by
      have h := i.1
      rw [e,mul_zero] at h
      exact pa.not_ge h
    have vp : 0 < v := Nat.pos_of_ne_zero fun e => by
      have h := j.1
      rw [e,mul_zero] at h
      exact pb.not_ge h
    have ub : u ≤ 4 := i.2.2.trans (Nat.mul_le_mul sa sb)
    have vb : v ≤ 4 := j.2.2.trans (Nat.mul_le_mul sb sc)
    have ans := finiteCheck ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ ⟨c-1,by omega⟩ ⟨d-1,by omega⟩
      ⟨u-1,by omega⟩ ⟨v-1,by omega⟩
    simp only [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb,Nat.sub_add_cancel pc,
      Nat.sub_add_cancel pd,Nat.sub_add_cancel up,Nat.sub_add_cancel vp] at ans
    exact lift _ ans h

theorem listed {K : Type} [Field K] {X : Array4 K} (h : ValidArray 2 X) :
    shapeOf (flatteningRanks X) ∈ catalogue :=
  (catalogue_fits _).mpr (fits h)

theorem nodup : binaryCatalogue.Nodup := by
  rw [← map_catalogue]
  exact List.Nodup.map (Function.LeftInverse.injective shape_tuple) (by decide +kernel)

variable (K : Type) [Field K]

theorem masks : ∀ p : Shape, p ∈ catalogue →
    ∃ n : ℕ, (∃ i j k l, sample K n i j k l ≠ 0) ∧ profile (sample K n) = p := by
  intro p h
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,⟨0,0,0,0,one_ne_zero⟩,at111111 K⟩
  · exact ⟨9,⟨0,0,0,0,one_ne_zero⟩,at112212 K⟩
  · exact ⟨33,⟨0,0,0,0,one_ne_zero⟩,at121222 K⟩
  · exact ⟨65,⟨0,0,0,0,one_ne_zero⟩,at122121 K⟩
  · exact ⟨129,⟨0,0,0,0,one_ne_zero⟩,at122222 K⟩
  · exact ⟨513,⟨0,0,0,0,one_ne_zero⟩,at211221 K⟩
  · exact ⟨1025,⟨0,0,0,0,one_ne_zero⟩,at212122 K⟩
  · exact ⟨2049,⟨0,0,0,0,one_ne_zero⟩,at212222 K⟩
  · exact ⟨4097,⟨0,0,0,0,one_ne_zero⟩,at221112 K⟩
  · exact ⟨8193,⟨0,0,0,0,one_ne_zero⟩,at221222 K⟩
  · exact ⟨16385,⟨0,0,0,0,one_ne_zero⟩,at222122 K⟩
  · exact ⟨36873,⟨0,0,0,0,one_ne_zero⟩,at222214 K⟩
  · exact ⟨32769,⟨0,0,0,0,one_ne_zero⟩,at222222 K⟩
  · exact ⟨4105,⟨0,0,0,0,one_ne_zero⟩,at222223 K⟩
  · exact ⟨24585,⟨0,0,0,0,one_ne_zero⟩,at222224 K⟩
  · exact ⟨577,⟨0,0,0,0,one_ne_zero⟩,at222232 K⟩
  · exact ⟨1057,⟨0,0,0,0,one_ne_zero⟩,at222233 K⟩
  · exact ⟨9283,⟨0,0,0,0,one_ne_zero⟩,at222234 K⟩
  · exact ⟨33345,⟨0,0,0,0,one_ne_zero⟩,at222241 K⟩
  · exact ⟨10305,⟨0,0,0,0,one_ne_zero⟩,at222242 K⟩
  · exact ⟨10307,⟨0,0,0,0,one_ne_zero⟩,at222243 K⟩
  · exact ⟨33825,⟨0,0,0,0,one_ne_zero⟩,at222244 K⟩

theorem realize {p : Shape} (hp : p ∈ catalogue) :
    ∃ X : Array4 K, ValidArray 2 X ∧ shapeOf (flatteningRanks X) = p := by
  obtain ⟨n,hn,h⟩ := masks K p hp
  refine ⟨pack (sample K n),?_,h⟩
  change ValidInput 2 (sample K n)
  exact ⟨hn,by simp [Bit],by simp [Bit],by simp [Bit],by simp [Bit]⟩

theorem realize_tuple {r : RankTuple} (hr : r ∈ binaryCatalogue) :
    ∃ X : Array4 K, ValidArray 2 X ∧ flatteningRanks X = r := by
  obtain ⟨X,h,e⟩ := realize K ((catalogue_iff r).mpr hr)
  exact ⟨X,h,shape_inj.mp e⟩

end Proof.Binary
