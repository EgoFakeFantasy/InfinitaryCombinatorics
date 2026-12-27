import MorassTwoLateLimit

/-! # A gap on every arrow reaching a marked output

For one marked output fix any incoming arrow. Move a gap beyond
its source, factor the arrow there, and use agreement below the
common output. The original arrow need not be part of the
construction of the marks.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate PermanentGap_d / morassTwoPermanentGap_m (F ξ y) in M :=
  ⟪∀ a m x, Leg_d(F,a,ξ,m) → rd_entry0_sat_l(x,y,m) → ArrowGap_d(m,x)⟫

set_predicate PermanentMarks_d / morassTwoPermanentMarks_m (F ξ q) in M :=
  ⟪∀ i y, rd_entry0_sat_l(i,y,q) → PermanentGap_d(F,ξ,y)⟫

theoremₛ gap_from_later (st : Stage Z F N) (ξn : M.mem ξ N) (ab : M.mem a b)
    (first : Leg_d F a ξ m) (last : Leg_d F b ξ n)
    (xy : Rd_entry_d x y m) (zy : Rd_entry_d z y n) (gap : ArrowGap_d n z) :
    ArrowGap_d m x := by
  obtain ⟨_,_,p,q,mul⟩ := st.factor ξn ab last.1 first
  obtain ⟨_,xr,ry⟩ := st.mid ξn p q first mul xy
  obtain rfl := (st.agree ξn last q zy ry).1
  obtain ⟨_,_,ca⟩ := st.cell (st.down ξn first.1)
  have bn := st.down ξn last.1
  obtain ⟨_,_,cb⟩ := st.cell bn
  obtain ⟨_,_,cz⟩ := st.cell ξn
  exact (gap.transfer st ξn last q zy ry).lift_last (st.arrow bn ca cb p)
    (st.arrow ξn cb cz q) (st.arrow ξn ca cz first) mul xr

theoremₛ LateFactor_d.gap (late : LateFactor_d F b ξ n g t a)
    (st : Stage Z F N) (ξn : M.mem ξ N) (mul : Product_d g n q)
    (old : RowMark_d F b γ g) (new : RowMark_d F ξ γ q)
    (ij : Rd_entry_d i j t) (jy : Rd_entry_d j y q)
    (first : Leg_d F a ξ m) (xy : Rd_entry_d x y m) : ArrowGap_d m x := by
  obtain ⟨_,_,_,ac,⟨p,v,h⟩,gaps⟩ := late
  obtain ⟨_,_,cb,ag⟩ := old
  obtain ⟨_,_,_,aq⟩ := new
  obtain ⟨_,ju⟩ := ag.get (aq.fn.bound_l jy).1
  obtain ⟨_,uz⟩ := st.get (st.down ξn v.1) p ⟨_,_,cb,(ag.fn.bound_l ju).2⟩
  obtain ⟨_,zy⟩ := st.get ξn v (st.bounds (st.down ξn v.1) p uz).2
  obtain rfl := aq.eq (mul _ _ _ ju (h _ _ _ uz zy)) jy
  exact gap_from_later st ξn ac first v xy zy (gaps _ _ _ _ ij ju uz)

theoremₛ RecurringLeg_d.permanent (recurs : RecurringLeg_d B Γ F b ξ n g)
    (plan : OrdinalPlan_d θ Λ B) (last : M.mem Γ Λ) (lim : M.IsLimitOrdinal Γ)
    (cw : Cell_d B Γ γ A) (st : Stage Z F N) (ξn : M.mem ξ N)
    (mul : Product_d g n q)
    (old : RowMark_d F b γ g) (new : RowMark_d F ξ γ q) : PermanentMarks_d F ξ q := by
  intro j y jy a m x p xy
  obtain ⟨_,_,_,aq⟩ := id new
  obtain ⟨l,t,_,s,ij⟩ := plan.covers last lim cw (aq.fn.bound_l jy).1
  exact (recurs l t s a p.1).gap st ξn mul old new ij jy p xy

end InfinitaryCombinatorics.Jensen.MorassTwo
