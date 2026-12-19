import InfinitaryCombinatorics.Constructible.OrdinalRanks

/-! # Reading and writing a single coherent sequence

The representation clause concerns only the graph and its domain.
Clubhood, the exact order-type bound and coherence pass separately
in each direction. Only the values at nonzero limits are recorded. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

/-- Two ordinal parameters, so an inner successor need not be a
cardinal of the ambient universe. -/
def ShortClubs (α : Ordinal.{u}) {θ : Ordinal.{u}}
    (C : θ.ToType → Set θ.ToType) : Prop :=
  CoherentClubs C ∧ ∀ x ∈ PcfProject.StrictLimitPoints univ, typeLT (C x) ≤ α

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α θ : Ordinal.{u}} {S F P : M.Domain}
variable {C : θ.ToType → Set θ.ToType}

/-- Exactly the domain, codomain and values of an internal graph. -/
structure Graph (C : θ.ToType → Set θ.ToType) (S F P : M.Domain) : Prop where
  limits : Width.Limits (E.val θ) S
  power : M.IsPowerSetOf P (E.val θ)
  fn : Fn0_d S P F
  read : ∀ x : θ.ToType, ∀ A, Rd_entry_d (E.point x) A F → E.row θ A = C x

def Represented (C : θ.ToType → Set θ.ToType) : Prop :=
  ∃ S F P, E.Graph C S F P

def rows (θ : Ordinal.{u}) (F : M.Domain) (x : θ.ToType) : Set θ.ToType :=
  {y | ∃ A, Rd_entry_d (E.point x) A F ∧ M.mem (E.point y) A}

theorem rows_graph (lim : Width.Limits (E.val θ) S) (pow : M.IsPowerSetOf P (E.val θ))
    (fn : Fn0_d S P F) : E.Graph (E.rows θ F) S F P := by
  refine ⟨lim,pow,fn,?_⟩
  intro x A e
  ext y
  refine ⟨fun m => ⟨A,e,m⟩,?_⟩
  rintro ⟨B,f,h⟩
  exact Transitions.value_unique fn f e ▸ h

variable {E}

theorem Graph.get (g : E.Graph C S F P)
    {x} (h : x ∈ PcfProject.StrictLimitPoints (univ : Set θ.ToType)) :
    ∃ A, Rd_entry_d (E.point x) A F := by
  obtain ⟨A,_,r⟩ := g.fn.2.1 _ ((E.at_limit g.limits x).mpr h)
  exact ⟨A,r⟩

theorem Graph.sub (g : E.Graph C S F P) {x A} (r : Rd_entry_d x A F) :
    M.MemberSubset A (E.val θ) :=
  (g.power A).mp (g.fn.bound_l r).2

theorem Graph.read_clubs (g : E.Graph C S F P)
    (sq : Jensen.System.ShortSystem (E.val α) (E.val θ) S F) : ShortClubs α C := by
  obtain ⟨_,_,_,r⟩ := sq
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨A,e⟩ := g.get hx
    rw [← g.read x A e]
    exact (E.club_iff (g.sub e) x hx).mp (r _ _ e).1
  · intro x hx y yx hy
    obtain ⟨A,e⟩ := g.get hx
    rw [← g.read x A e] at hy ⊢
    obtain ⟨ys,t⟩ := (r _ _ e).2.2 _ (E.acc_iff.mpr ⟨yx,hy⟩)
    obtain ⟨B,_,f⟩ := g.fn.2.1 _ ys
    rw [← g.read y B f]
    exact (E.trace_iff (g.sub e) (g.sub f) y).mp (t _ f)
  intro x hx
  obtain ⟨A,e⟩ := g.get hx
  exact Eq.mp (congrArg (fun a : Set θ.ToType => typeLT a ≤ α) (g.read x A e))
    (E.type_le (r _ _ e).2.1 θ)

theorem Graph.write_clubs (g : E.Graph C S F P) (h : ShortClubs α C) :
    Jensen.System.ShortSystem (E.val α) (E.val θ) S F := by
  refine ⟨P,g.power,g.fn,?_⟩
  intro z A e
  have zs := (g.fn.bound_l e).1
  obtain ⟨x,rfl⟩ := E.points ((g.limits _).mp zs).1
  have hx := (E.at_limit g.limits x).mp zs
  refine ⟨(E.club_iff (g.sub e) x hx).mpr ?_,(E.short_iff (g.sub e) α).mpr ?_,?_⟩
  · rw [g.read _ _ e]
    exact h.1.1 _ hx
  · rw [g.read _ _ e]
    exact h.2 _ hx
  intro a t
  obtain ⟨y,yx,rfl⟩ := E.below t.1
  have hy := (E.acc_iff.mp t).2
  rw [g.read _ _ e] at hy
  refine ⟨(E.at_limit g.limits y).mpr (PcfProject.strictLimitPoints_mono (subset_univ _) hy),?_⟩
  intro B f
  apply (E.trace_iff (g.sub e) (g.sub f) y).mpr
  rw [g.read _ _ f,g.read _ _ e]
  exact h.1.2 _ hx _ yx hy

theorem holds_iff (E : Ordinals.{u,v} M) (α θ : Ordinal.{u}) :
    Holds (E.val α) (E.val θ) ↔
      ∃ C : θ.ToType → Set θ.ToType, E.Represented C ∧ ShortClubs α C := by
  constructor
  · rintro ⟨S,lim,F,h⟩
    obtain ⟨P,pow,fn,rows⟩ := h
    have g := E.rows_graph lim pow fn
    exact ⟨_,⟨S,F,P,g⟩,g.read_clubs ⟨P,pow,fn,rows⟩⟩
  rintro ⟨C,⟨S,F,P,g⟩,h⟩
  exact ⟨S,g.limits,F,g.write_clubs h⟩

end Ordinals

end InfinitaryCombinatorics.Constructible
