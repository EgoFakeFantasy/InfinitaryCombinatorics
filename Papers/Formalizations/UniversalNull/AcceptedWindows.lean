import Formalizations.UniversalNull.DiffuseBounds

/-! At a digit keep its clopen only on the condition where its
mass comparison succeeds. Otherwise the selected window is empty. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable (u : WindowBound M) (d : Digits M)

def WindowBound.accept (j n : ℕ) := d.val j n ⊓ u.allow j (windowAt n)

open Classical in
def WindowBound.selected (w : Point M) (j : ℕ) : Window :=
  if h : ∃ n, w (u.accept d j n) then windowAt h.choose else ⊥

theorem WindowBound.select_eq (w : Point M) (j n : ℕ) (k : w (u.accept d j n)) :
    u.selected d w j = windowAt n := by
  have l : ∃ m, w (u.accept d j m) := ⟨n,k⟩
  rw [selected,dif_pos l]
  apply congrArg windowAt
  by_contra e
  have h : w (d.val j l.choose ⊓ d.val j n) := by
    rw [InfHomClass.map_inf]
    exact ⟨(trace_le _ _).mpr inf_le_left l.choose_spec,(trace_le _ _).mpr inf_le_left k⟩
  simp [d.sep _ _ _ e] at h

theorem WindowBound.select_meas (j : ℕ) (W : Window) :
    MeasurableSet {w | u.selected d w j = W} := by
  classical
  let O := ⋃ n, traceSet (u.accept d j n)
  let R := ⋃ n, ⋃ _ : windowAt n = W, traceSet (u.accept d j n)
  have e : {w | u.selected d w j = W} = R ∪ (Oᶜ ∩ {w | (⊥ : Window) = W}) := by
    ext w
    simp only [R,O,mem_setOf_eq,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff,
      traceSet,exists_prop]
    by_cases h : ∃ n, w (u.accept d j n)
    · obtain ⟨n,k⟩ := h
      rw [u.select_eq d w j n k]
      refine ⟨fun e => Or.inl ⟨n,e,k⟩,?_⟩
      rintro (⟨m,e,l⟩|t)
      · exact (u.select_eq d w j n k).symm.trans ((u.select_eq d w j m l).trans e)
      exact (t.1 ⟨n,k⟩).elim
    rw [selected,dif_neg h]
    exact ⟨fun e => Or.inr ⟨h,e⟩,fun k => k.elim
      (fun ⟨n,_,t⟩ => (h ⟨n,t⟩).elim) And.right⟩
  rw [e]
  exact (isOpen_iUnion fun n => isOpen_iUnion (fun _ => trace_open _)).measurableSet.union
    ((isOpen_iUnion fun n => trace_open _).measurableSet.compl.inter (by by_cases h : (⊥ : Window) = W <;> simp [h]))

theorem WindowBound.select_small (r : u.Reads x μ) (j : ℕ) :
    μ (u.selected d x j : Set Bits) ≤ budget j := by
  unfold selected
  split
  · rename_i h
    exact (r _ _).mp ((trace_le _ _).mpr inf_le_right h.choose_spec)
  change μ ∅ ≤ _
  simp

theorem WindowBound.hit_read (a : ℕ → M) :
    ∀ᶠ w in residual (Point M), ∀ j, w (u.hit d a j) → pointName a w ∈ u.selected d w j := by
  filter_upwards [eventually_countable_forall.mpr fun j => stone_exists
    (fun m => u.accept d j m ⊓ inWindow a (windowAt m))] with w e j h
  obtain ⟨n,k⟩ := (e j).mp h
  rw [InfHomClass.map_inf] at k
  rw [u.select_eq d w j n k.1]
  exact (Set.ext_iff.mp (trace_window a _) w).mp k.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
