import Mathlib.MeasureTheory.Constructions.UnitInterval
import Formalizations.UniversalNull.WindowHit

/-! Singletons among the lower real names can be put directly into
the list of hulls. Use a maximal disjoint refinement of the small clopen
neighbourhoods at each precision. -/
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

variable {μ : Measure Bits}

theorem small_window [IsFiniteMeasure μ] [NullSingletonClass μ] (x : Bits) (j : ℕ) :
    ∃ W : Window, x ∈ W ∧ μ (W : Set Bits) ≤ budget j := by
  have a : μ {x} < budget j := by
    rw [measure_singleton]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  obtain ⟨U,k,h,m⟩ := Set.exists_isOpen_lt_of_lt _ _ a
  obtain ⟨V,c,xv,v⟩ := compact_exists_isClopen_in_isOpen h (k (Set.mem_singleton x))
  exact ⟨⟨V,c⟩,xv,(measure_mono v).trans m.le⟩

theorem small_partition (μ : Measure Bits) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (x : ℕ → M) (j : ℕ) :
    ∃ f : Window → M, (⨆ W, f W) = ⊤ ∧ (∀ V W, V ≠ W → f V ⊓ f W = ⊥) ∧
      (∀ W, f W ≠ ⊥ → μ (W : Set Bits) ≤ budget j) ∧ ∀ W, f W ≤ inWindow x W := by
  classical
  let v (W : ULift.{u} Window) : M :=
    if μ (W.down : Set Bits) ≤ budget j then inWindow x W.down else ⊥
  have total : (⨆ W, v W) = ⊤ := by
    apply top_unique
    apply (trace_le _ _).mp
    intro w _
    obtain ⟨W,h,b⟩ := small_window (μ := μ) (pointName x w) j
    apply (trace_le _ _).mpr (le_iSup v (ULift.up W))
    have eq : v (ULift.up W) = inWindow x W := if_pos b
    rwa [eq,trace_window]
  obtain ⟨p,l,e,d⟩ := refine_cover v total
  refine ⟨fun W => p (ULift.up W),top_unique (e.ge.trans (iSup_le ?_)),
    fun V W h => d _ _ (fun z => h (congrArg ULift.down z)),?_,?_⟩
  · rintro ⟨W⟩
    exact le_iSup (fun W => p (ULift.up W)) W
  · intro W n
    by_contra a
    exact n (bot_unique ((l _).trans_eq (if_neg a)))
  intro W
  apply (l _).trans
  unfold v
  split <;> simp

theorem singleton_hull (μ : Measure Bits) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (x : ℕ → M) : ∃ p : NullHull μ M, p.belongs x = ⊤ := by
  choose f t d s r using small_partition μ x
  let p : NullHull μ M := {
    val j _ := f j
    total j _ := t j
    sep j _ := d j
    small j _ := s j
    inc := fun j _ _ _ W V h => le_of_eq (Classical.byContradiction fun e => h (d j W V e)) }
  refine ⟨p,top_unique (le_iInf fun j => le_iSup_of_le 0 ?_)⟩
  change ⊤ ≤ ⨆ W, f j W ⊓ inWindow x W
  exact (t j).ge.trans (iSup_mono fun W => le_inf le_rfl (r j W))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
