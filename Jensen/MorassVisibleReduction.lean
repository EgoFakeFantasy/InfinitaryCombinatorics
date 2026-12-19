import MorassSpanProjection

/-! # Commuting two collapses

Write H for the hull on the large seed and J for the hull on the
intermediate seed. Visibility says that the collapse of H takes J
exactly onto the visible part of the collapsed carrier. Restricting
and changing coordinates constructs the collapse of the image of J.
Uniqueness will make this work in both directions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate VisibleReduction_d / visibleReduction_m (X H J) in M :=
  ⟪∃ V ∈ X, ∃ g, Formula.satisfies_isTransitive_iff(V) ∧ Transitions.iso_sat(H,V,g) ∧
    ∀ x y, rd_entry0_sat_l(x,y,g) → (x ∈ J ↔ y ∈ X)⟫

theoremₛ visible_reduction_iff (Z : M.Models ZF) (g : Mc_iso_d H V f)
    (tv : M.TransitiveSet V) : VisibleReduction_d X H J ↔
    M.mem V X ∧ ∀ x y, Rd_entry_d x y f → (M.mem x J ↔ M.mem y X) := by
  constructor
  · rintro ⟨W,wx,k,tw,h,eq⟩
    obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
      g.toMc_map_d h.toMc_map_d tv tw
    exact ⟨wx,eq⟩
  rintro ⟨vx,eq⟩
  exact ⟨V,vx,f,tv,g,eq⟩

set_predicate ShiftEdge_d / shiftEdgeMorass_m (J j f a b) in M :=
  ⟪∃ x ∈ J, ∃ y, rd_entry0_sat_l(x,a,j) ∧ rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,b,j)⟫

theoremₛ shift_collapse (Z : M.Models ZF) (iso : Mc_iso_d Y P j)
    (tp : M.TransitiveSet P) (g : Mc_iso_d H V f)
    (vw : Rd_entry_d V W j) (cp : Copies_d j J D) (jh : M.MemberSubset J H)
    (fit : ∀ x y, Rd_entry_d x y f → (M.mem x J ↔ M.mem y Y)) :
    ∃ k, Mc_iso_d D W k ∧ ∀ a b, Rd_entry_d a b k ↔ ShiftEdge_d J j f a b := by
  let I := pairs Z
  obtainₛ k, fn, read := ⟪a ∈ D ↦ b ∈ W | ShiftEdge_d(J,j,f,a,b)⟫ using I
  case total =>
    intro a ad
    obtain ⟨x,xj,xa⟩ := cp.2 _ ad
    obtain ⟨y,_,xy⟩ := g.function.2.1 _ (jh _ xj)
    obtain ⟨b,_,yb⟩ := iso.function.2.1 _ ((fit _ _ xy).mp xj)
    exact ⟨b,x,xj,y,xa,xy,yb⟩
  case bound =>
    rintro a b _ ⟨_,_,_,_,xy,yb⟩
    exact (iso.member _ _ _ _ yb vw).mp (g.function.bound_l xy).2
  case unique =>
    rintro a _ b c ⟨x,_,y,xa,xy,yb⟩ ⟨u,_,v,ua,uv,vc⟩
    obtain rfl := iso.injective _ _ _ xa ua
    obtain rfl := Transitions.value_unique g.function xy uv
    exact Transitions.value_unique iso.function yb vc
  have val a b : Rd_entry_d a b k ↔ ShiftEdge_d J j f a b := by
    refine (read a b).trans ⟨And.right,fun s => ⟨?_,s⟩⟩
    obtain ⟨_,xj,_,xa,_⟩ := s
    exact (cp.at_edge iso xa).mp xj
  refine ⟨k,⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,?_⟩,val⟩
  · intro b bw
    obtain ⟨y,yv,yb⟩ := Transitions.pull iso tp vw bw
    obtain ⟨x,xy⟩ := g.onto _ yv
    have xj := (fit _ _ xy).mpr (iso.function.bound_l yb).1
    obtain ⟨a,_,xa⟩ := cp.1 _ xj
    exact ⟨a,(val _ _).mpr ⟨x,xj,y,xa,xy,yb⟩⟩
  · intro a c b d ab cd
    obtain ⟨x,_,y,xa,xy,yb⟩ := (val _ _).mp ab
    obtain ⟨u,_,v,uc,uv,vd⟩ := (val _ _).mp cd
    exact (iso.member _ _ _ _ xa uc).symm.trans
      ((g.member _ _ _ _ xy uv).trans (iso.member _ _ _ _ yb vd))
  intro a c b ab cb
  obtain ⟨x,_,y,xa,xy,yb⟩ := (val _ _).mp ab
  obtain ⟨u,_,v,uc,uv,vb⟩ := (val _ _).mp cb
  obtain rfl := iso.injective _ _ _ yb vb
  obtain rfl := g.injective _ _ _ xy uv
  exact Transitions.value_unique iso.function xa uc

theoremₛ VisibleReduction_d.factor (big : VisibleReduction_d Y H J)
    (Z : M.Models ZF) (iso : Mc_iso_d Y P j) (tp : M.TransitiveSet P)
    (cp : Copies_d j J D) (sub : Copies_d j I E) (base : Copies_d j X Q)
    (ij : M.MemberSubset I J) (jh : M.MemberSubset J H) :
    VisibleReduction_d X H I ↔ VisibleReduction_d Q D E := by
  obtain ⟨V,vy,f,tv,g,fit⟩ := big
  obtain ⟨W,_,vw⟩ := iso.function.2.1 _ vy
  have tw := Transitions.transitive_image iso tp vw tv
  obtain ⟨k,r,val⟩ := shift_collapse Z iso tp g vw cp jh fit
  rw [visible_reduction_iff Z g tv,visible_reduction_iff Z r tw]
  refine and_congr (base.at_edge iso vw) ?_
  constructor
  · intro agree a b ab
    obtain ⟨x,_,y,xa,xy,yb⟩ := (val _ _).mp ab
    exact (sub.at_edge iso xa).symm.trans ((agree x y xy).trans (base.at_edge iso yb))
  intro agree x y xy
  have both (xj : M.mem x J) : M.mem x I ↔ M.mem y X := by
    obtain ⟨a,_,xa⟩ := cp.1 _ xj
    obtain ⟨b,_,yb⟩ := iso.function.2.1 _ ((fit _ _ xy).mp xj)
    have ab := (val a b).mpr ⟨x,xj,y,xa,xy,yb⟩
    exact (sub.at_edge iso xa).trans ((agree _ _ ab).trans (base.at_edge iso yb).symm)
  exact ⟨fun xi => (both (ij _ xi)).mp xi,
    fun yx => (both ((fit _ _ xy).mpr (base.left iso _ yx))).mpr yx⟩

theoremₛ VisibleReduction_d.controls (vis : VisibleReduction_d X H J)
    (arc : Archive Z ω T A) (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ) (old : Earlier_d W s v)
    (fq : Finite_d (pairs Z) ω q) (kq : M.mem κ q)
    (h : Hull_d U B v κ q q H) (qj : M.MemberSubset q J) :
    ∃ V, M.mem V X ∧ ∃ m, M.MemberSubset m X ∧ Controls_d (pairs Z) ω A κ β B v q V m := by
  obtain ⟨V,m,j,iso,tv,cp,c⟩ := hull_control arc loc sm wk old fq kq h
  obtain ⟨vx,fit⟩ := (visible_reduction_iff Z iso tv).mp vis
  refine ⟨V,vx,m,?_,c⟩
  intro a am
  obtain ⟨x,xq,xa⟩ := cp.2 _ am
  exact (fit _ _ xa).mp (qj _ xq)

end InfinitaryCombinatorics.Jensen.Morass
