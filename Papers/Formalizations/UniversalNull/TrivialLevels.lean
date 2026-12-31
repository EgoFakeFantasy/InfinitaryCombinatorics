import Formalizations.UniversalNull.TrivialBits
import Formalizations.UniversalNull.ClopenCovers

/-! The clopen cover test in the two-element Boolean algebra agrees
with classical outer measure even on nonmeasurable sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

def plainCuts (P : LawCuts) : CutTable Prop := ⟨P⟩

theorem plain_valid (t : CutTable Prop) : t.Valid ⊤ ↔ CutValid t.val := by
  have eq (x : Point Prop) : t.profile x = t.val := by
    funext W q
    exact propext (point_prop x _)
  constructor
  · intro h
    have d : (⊤ : Prop) ≤ CutValid t.val := by
      apply (trace_residual_le _ _).mp
      filter_upwards [h] with x k hx
      rw [point_prop]
      rw [eq x] at k
      exact k hx
    exact d trivial
  intro h
  exact Eventually.of_forall fun x _ => by rw [eq]; exact h

theorem plain_row (R : Window → Prop) (x : ℕ → Prop) :
    rowHit R x ↔ ∃ W, R W ∧ truthBits x ∈ W := by
  simp only [rowHit,iSup_Prop_eq,inf_Prop_eq,plain_window]

theorem plain_levels (A : RealFamily Prop) (t : CutTable Prop) :
    (∀ j, ∃ R, OpenLevel A t.bounds ⊤ j R) ↔ CutOuter t.val (plainSet A) := by
  constructor
  · intro h j
    obtain ⟨R,g⟩ := h j
    refine ⟨{W | R W},g.empty trivial,fun W a V b => g.join W V ⟨⟨trivial,a⟩,b⟩,
      fun W a => g.small W ⟨trivial,a⟩,?_⟩
    intro x hx
    obtain ⟨W,u,v⟩ := (plain_row _ _).mp (g.cover (truthBits.symm x) ⟨trivial,hx⟩)
    exact ⟨W,u,by rwa [Equiv.apply_symm_apply] at v⟩
  intro h j
  obtain ⟨R,d,k,p,c⟩ := h j
  refine ⟨fun W => W ∈ R,fun _ => d,fun W V r => k W r.1.2 V r.2,fun W r => p W r.2,?_⟩
  intro x r
  apply (plain_row (fun W => W ∈ R) x).mpr
  apply c (truthBits x)
  change A.val (truthBits.symm (truthBits x))
  rw [Equiv.symm_apply_apply]
  exact r.2

theorem plain_null (A : RealFamily Prop) (t : CutTable Prop) (h : t.Valid ⊤) :
    A.NullAt t.bounds ⊤ ↔ CutOuter t.val (plainSet A) :=
  (RealFamily.null_iff_levels h.diffuse).trans (plain_levels A t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
