import MorassTwoStemLaw
import MorassTwoThroughMarks

/-! # The same lifted list for all final factors

Two final factors may have different values at the end of their
domains. On the preimages of the scheduled marks they must give
the same lift by uniqueness of ancestors.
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

theoremₛ StemLeg_d.hits (p₀ : StemLeg_d F κ ξ d a ξ n) (st : Stage Z F N)
    (ξn : M.mem ξ N) (d₀ : Leg_d F κ ξ d) (hits : HitsMarks_d q d) :
    HitsMarks_d q n := by
  obtain ⟨l,_,_,u,v,h⟩ := p₀
  obtain rfl := v.unique (Stem_d.last d₀) st ξn d₀
  intro j y jy
  obtain ⟨_,xy⟩ := hits _ _ jy
  obtain ⟨_,_,e⟩ := st.mid ξn u.1 l d₀ h xy
  exact ⟨_,e⟩

theoremₛ MarkPullback_d.same_row (h : MarkPullback_d m u t f)
    (h' : MarkPullback_d m v t g) (st : Stage Z F N) (ξn : M.mem ξ N)
    (f₀ : Leg_d F a ξ f) (g₀ : Leg_d F a ξ g) (ar : Arrow_d σ γ m)
    (old : RowMark_d F a σ u) (new : RowMark_d F a σ v)
    (last : RowMark_d F ξ γ t) : u = v := by
  obtain ⟨_,_,cu,au⟩ := old
  obtain ⟨_,_,cv,av⟩ := new
  obtain ⟨_,_,_,at₀⟩ := last
  apply graph_eq Z au.fn av.fn
  intro i x y ix iy
  obtain ⟨_,ij⟩ := ar.get (au.fn.bound_l ix).1
  obtain ⟨_,e⟩ := st.get ξn f₀ ⟨_,_,cu,(au.fn.bound_l ix).2⟩
  obtain ⟨_,v⟩ := st.get ξn g₀ ⟨_,_,cv,(av.fn.bound_l iy).2⟩
  obtain rfl := at₀.eq (h.1 _ _ _ _ ix ij e) (h'.1 _ _ _ _ iy ij v)
  exact st.uniq ξn ⟨_,f₀,e⟩ ⟨_,g₀,v⟩

theoremₛ TimedMark_d.lift (timed : TimedMark_d C κ F ξ q p t)
    (ctx : Timing Z κ γ F N ξ q) (ok : M.IsOrdinal κ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (last : RowMark_d F ξ γ t)
    (ha : Rd_entry_d h a p) (ch : Cell_d C h σ A) (at₀ : Map_d C h κ m)
    (leg : Leg_d F a ξ n) (hits : HitsMarks_d q n) :
    ∃ r, RowMark_d F a σ r ∧ MarkPullback_d m r t n := by
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨_,_,ct,at'⟩ := last
  have an' := ctx.st.down ctx.ξn leg.1
  obtain ⟨_,_,ca⟩ := ctx.st.cell an'
  obtain ⟨_,ar,w⟩ := (timed.exact_image ctx ok plan clock ha at₀ leg hits).lift Z
    (ctx.st.row an' ca).1 (plan.2.2.1.arrow plan.1.predecessor_mem ch c at₀) at'
    (ctx.st.arrow ctx.ξn ca ct leg)
  exact ⟨_,⟨_,_,ca,ar⟩,w⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
