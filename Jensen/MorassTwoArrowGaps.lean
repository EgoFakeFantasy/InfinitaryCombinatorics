import MorassTwoRequestPlan

/-! # Gaps in a horizontal arrow

A gap at x means that there is a point strictly below f(x) and
strictly above the images of all predecessors of x. This includes
the empty initial segment. The property is invariant under agreement
through x, and composition has an exact two-factor test.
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


set_predicate ArrowGap_d / morassTwoArrowGap_m (f x) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,f) ∧ ∃ t ∈ y,
    ∀ u ∈ x, ∀ v, rd_entry0_sat_l(u,v,f) → v ∈ t⟫

namespace ArrowGap_d

theoremₛ transfer (gap : ArrowGap_d f x) (st : Stage Z D N)
    (jn : M.mem j N) (p : Map_d D i j f) (q : Map_d D i j g)
    (e : Rd_entry_d x y f) (d : Rd_entry_d x y g) : ArrowGap_d g x := by
  obtain ⟨_,h,t,ty,all⟩ := gap
  obtain rfl := st.value jn p h e
  have a := st.agree jn q p d e
  exact ⟨_,d,t,ty,fun _ l _ u => all _ l _ (a.2 _ l _ u)⟩

theoremₛ not_fixed (gap : ArrowGap_d f x) (Z : M.Models ZF) (p : Arrow_d a b f)
    (oa : M.IsOrdinal a) (fix : Fixed_d a f) : False := by
  obtain ⟨_,e,t,l,h⟩ := gap
  have xa := (p.fn.bound_l e).1
  obtain rfl := p.eq (fix _ xa) e
  exact KP.mem_irrefl_d (ZF.modelsKP Z) t (h _ l _ (fix _ (oa.transitive _ xa _ l)))

theoremₛ lift_first (gap : ArrowGap_d f x) (af : Arrow_d a b f) (ag : Arrow_d b c g)
    (ah : Arrow_d a c h) (ob : M.IsOrdinal b) (mul : Product_d f g h) : ArrowGap_d h x := by
  obtain ⟨y,xy,t,ty,prior⟩ := gap
  have yb := (af.fn.bound_l xy).2
  obtain ⟨_,e⟩ := ag.get yb
  obtain ⟨u,d⟩ := ag.get (ob.transitive _ yb _ ty)
  refine ⟨_,mul _ _ _ xy e,u,(ag.strict d e).mp ty,?_⟩
  intro r rx s rs
  obtain ⟨_,rv⟩ := af.get (ah.fn.bound_l rs).1
  obtain ⟨_,vw⟩ := ag.get (af.fn.bound_l rv).2
  obtain rfl := ah.eq rs (mul _ _ _ rv vw)
  exact (ag.strict vw d).mp (prior _ rx _ rv)

theoremₛ lift_last (gap : ArrowGap_d g y) (af : Arrow_d a b f) (ag : Arrow_d b c g)
    (ah : Arrow_d a c h) (mul : Product_d f g h) (xy : Rd_entry_d x y f) :
    ArrowGap_d h x := by
  obtain ⟨_,e,t,l,prior⟩ := gap
  refine ⟨_,mul _ _ _ xy e,t,l,?_⟩
  intro r rx s rs
  obtain ⟨_,rv⟩ := af.get (ah.fn.bound_l rs).1
  obtain ⟨_,vw⟩ := ag.get (af.fn.bound_l rv).2
  obtain rfl := ah.eq rs (mul _ _ _ rv vw)
  exact prior _ ((af.strict rv xy).mp rx) _ vw

theoremₛ factors (gap : ArrowGap_d h x) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h)
    (oc : M.IsOrdinal c) (mul : Product_d f g h) (xy : Rd_entry_d x y f) :
    ArrowGap_d f x ∨ ArrowGap_d g y := by
  obtain ⟨z,xz,t,tz,prior⟩ := gap
  obtain ⟨_,e⟩ := ag.get (af.fn.bound_l xy).2
  obtain rfl := ah.eq xz (mul _ _ _ xy e)
  by_cases h' : ∀ u, M.mem u y → ∀ v, Rd_entry_d u v g → M.mem v t
  · exact .inr ⟨_,e,t,tz,h'⟩
  left
  apply Classical.byContradiction
  intro no
  apply h'
  intro u uy v uv
  apply Classical.byContradiction
  intro bad
  refine no ⟨_,xy,u,uy,?_⟩
  intro r rx s rs
  obtain ⟨w,sw⟩ := ag.get (af.fn.bound_l rs).2
  have wt := prior _ rx _ (mul _ _ _ rs sw)
  have wc := (ag.fn.bound_l sw).2
  rcases oc.compare_eq_l Z.1 wc (ag.fn.bound_l uv).2 with eq|wv|vw
  · exact (bad (eq ▸ wt)).elim
  · exact (ag.strict sw uv).mpr wv
  exact (bad ((oc.mem (oc.transitive _ (ah.fn.bound_l xz).2 _ tz)).transitive _ wt _ vw)).elim

end ArrowGap_d

end InfinitaryCombinatorics.Jensen.MorassTwo
