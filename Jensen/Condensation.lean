import BaseBottom

/-! # Internal condensation statement

Keep the map in the model, including its action on arbitrary closed
subsets of the hull. In the bounded case the same map works for any
larger source. The height bound is by inclusion of ordinals. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Collapse_d / collapse_m (ω U L X V N j) in M using I :=
  ⟪Transitions.iso_sat(X,V,j) ∧ Respects_d(j,L,N) ∧
    (∀ x y, rd_entry0_sat_l(x,y,j) → Formula.satisfies_isOrdinal_iff(y) →
      Formula.satisfies_isOrdinal_iff(x)) ∧
    ∀ Y T, Copies_d(j,Y,T) → (Floor_d(ω,U,Y) ↔ Floor_d(ω,V,T))⟫

set_predicate Condenses_d / condenses_m (ω γ U L) in M using I :=
  ⟪∀ X, Incl_d(X,U) → Floor_d(ω,U,X) →
    ∃ δ V N j, Incl_d(δ,γ) ∧ Layer_d(ω,δ,V,N) ∧ Collapse_d(ω,U,L,X,V,N,j)⟫

end

def PriorCollapse (Z : M.Models ZF) (ω γ : M.Domain) : Prop :=
  ∀ {δ V N}, M.mem δ γ → Layer_d (pairs Z) ω δ V N → Condenses_d (pairs Z) ω δ V N

theoremₛ Collapse_d.chart (h : Collapse_d (pairs Z) ω U L X V N j)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L) (r : Layer_d (pairs Z) ω δ V N)
    (xu : M.MemberSubset X U) (f : Floor_d (pairs Z) ω U X) :
    Chart Z ω U L X V N j :=
  ⟨hw,f.1,xu,l.tr hw,r.tr hw,l.well hw,r.well hw,h.1,h.2.1,h.2.2.1⟩

theoremₛ identity_collapse (Z : M.Models ZF) (ω U L : M.Domain) :
    ∃ j, Collapse_d (pairs Z) ω U L U U L j := by
  obtain ⟨j,fn,r⟩ := fn0_identity_l (ZF.modelsKP Z) U
  have eq {x y} (e : Rd_entry_d x y j) : x = y := ((r _ _).mp e).2
  have iso : Mc_iso_d U U j := by
    refine ⟨⟨fn,fun x m => ⟨x,(r x x).mpr ⟨m,rfl⟩⟩,?_⟩,fun _ _ _ e f =>
      (eq e).trans (eq f).symm⟩
    intro x y p q e f
    rw [eq e,eq f]
  refine ⟨j,iso,?_,?_,?_⟩
  · intro x y p q e f
    rw [eq e,eq f]
  · exact fun _ _ e a => (eq e).symm ▸ a
  intro Y T cp
  have same : Y = T := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro xy
      obtain ⟨y,yt,e⟩ := cp.1 x xy
      exact (eq e).symm ▸ yt
    intro xt
    obtain ⟨y,yy,e⟩ := cp.2 x xt
    exact eq e ▸ yy
  rw [same]

theoremₛ Collapse_d.enlarge (h : Collapse_d (pairs Z) ω U L X V N j)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L)
    (xu : M.MemberSubset X U) (g : Grows_d U L T R) :
    Collapse_d (pairs Z) ω T R X V N j := by
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · intro x y a b e f
    exact (g.test (xu _ (h.1.function.bound_l e).1) (xu _ (h.1.function.bound_l f).1)).trans
      (h.2.1 _ _ _ _ e f)
  intro Y W cp
  exact Iff.trans ⟨fun c => c.lower g.1,fun c => c.lift hw l (sub_comp (cp.left h.1) xu) T⟩
    (h.2.2.2 _ _ cp)

theoremₛ collapse_bounded (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L)
    (ih : PriorCollapse Z ω γ) (f : Floor_d (pairs Z) ω U X)
    (d : M.mem δ γ) (r : Layer_d (pairs Z) ω δ V N) (xv : M.MemberSubset X V) :
    ∃ ξ T R j, M.MemberSubset ξ γ ∧ Layer_d (pairs Z) ω ξ T R ∧
      Collapse_d (pairs Z) ω U L X T R j := by
  have g := r.grows l hw d
  obtain ⟨ξ,T,R,j,b,t,c⟩ := ih d r X xv (f.lower g.1)
  exact ⟨ξ,T,R,j,sub_comp b (l.ord.transitive _ d),t,c.enlarge hw r xv g⟩

end InfinitaryCombinatorics.Jensen.Fine
