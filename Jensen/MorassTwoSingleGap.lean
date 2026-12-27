import MorassTwoFoldLift

/-! # An ordinal arrow with one permitted jump

Specify the point that can jump and its image. Even if the arrow
does not cover the final segment of the target, its whole graph is
then determined.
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

set_predicate SingleGap_d / morassTwoSingleGap_m (f x y) in M :=
  ⟪Fixed_d(x,f) ∧ rd_entry0_sat_l(x,y,f) ∧ ∀ t, ArrowGap_d(f,t) → Same_d(t,x)⟫

/-- Agreement at all jumps of the first arrow suffices for pointwise comparison. -/
theoremₛ no_drop_at_gaps (af : Arrow_d a b f) (Z : M.Models ZF)
    (ag : Arrow_d a b g) (ob : M.IsOrdinal b)
    (hit : ∀ t, ArrowGap_d f t → ∃ y, Rd_entry_d t y f ∧ Rd_entry_d t y g)
    (iu : Rd_entry_d i u f) (iv : Rd_entry_d i v g) : ¬ M.mem v u := by
  intro vu
  obtainₛ B, read := ⟪j ∈ a | ∃ r s, rd_entry0_sat_l(j,r,f) ∧
    rd_entry0_sat_l(j,s,g) ∧ s ∈ r⟫
  have entry {j r s} (h : Rd_entry_d j r f) (e : Rd_entry_d j s g) (sr : M.mem s r) :
      M.mem j B := (read _).mpr ⟨(af.fn.bound_l h).1,r,s,h,e,sr⟩
  obtain ⟨j,m,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨i,entry iu iv vu⟩
  obtain ⟨_,r,s,jr,js,sr⟩ := (read _).mp m
  have gap : ArrowGap_d f j := by
    refine ⟨r,jr,s,sr,?_⟩
    intro k kj t kt
    obtain ⟨d,kd⟩ := ag.get (af.fn.bound_l kt).1
    have ds := (ag.strict kd js).mp kj
    rcases ob.compare_eq_l Z.1 (af.fn.bound_l kt).2 (ag.fn.bound_l kd).2 with rfl|l|l
    · exact ds
    · exact (ob.mem (ag.fn.bound_l js).2).transitive _ ds _ l
    exact (least k (entry kt kd l) kj).elim
  obtain ⟨_,p,q⟩ := hit _ gap
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (((ag.eq js q).trans (af.eq p jr)) ▸ sr)

theoremₛ SingleGap_d.no_drop (p₀ : SingleGap_d f x y) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Arrow_d a b g) (ob : M.IsOrdinal b)
    (xy : Rd_entry_d x y g) (iu : Rd_entry_d i u f) (iv : Rd_entry_d i v g) :
    ¬ M.mem v u := by
  apply no_drop_at_gaps af Z ag ob _ iu iv
  intro t gap
  obtain rfl := p₀.2.2 _ gap
  exact ⟨_,p₀.2.1,xy⟩

theoremₛ SingleGap_d.unique (h : SingleGap_d f x y) (t : SingleGap_d g x y)
    (Z : M.Models ZF) (af : Arrow_d a b f) (ag : Arrow_d a b g) (ob : M.IsOrdinal b) : f = g := by
  apply graph_eq Z af.fn ag.fn
  intro i u v iu iv
  rcases ob.compare_eq_l Z.1 (af.fn.bound_l iu).2 (ag.fn.bound_l iv).2 with e|e|e
  · exact e
  · exact (t.no_drop Z ag af ob h.2.1 iv iu e).elim
  exact (h.no_drop Z af ag ob t.2.1 iu iv e).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
