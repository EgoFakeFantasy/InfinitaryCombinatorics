import Formalizations.UniversalNull.BooleanSeparation
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-! On Cantor space every nonnegative normalized additive function
on the clopens extends to a Borel probability. The premeasure step
uses compactness for decreasing closed sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

def clopenRing : Set (Set Bits) := {s | IsClopen s}

theorem clopen_ring : IsSetRing clopenRing where
  empty_mem := isClopen_empty
  union_mem := fun _ _ (hs : IsClopen _) (ht : IsClopen _) => hs.union ht
  sdiff_mem := fun _ _ (hs : IsClopen _) (ht : IsClopen _) => hs.inter ht.compl

theorem clopen_generate :
    (inferInstance : MeasurableSpace Bits) = MeasurableSpace.generateFrom clopenRing := by
  exact (show (inferInstance : MeasurableSpace Bits) = borel Bits from
    BorelSpace.measurable_eq).trans isTopologicalBasis_isClopen.borel_eq_generateFrom

theorem clopen_subadditive (m : AddContent ℝ≥0∞ clopenRing)
    (fin : ∀ s ∈ clopenRing, m s ≠ ∞) : m.IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum clopen_ring
  refine fun f a b c => addContent_iUnion_eq_sum_of_tendsto_zero clopen_ring m fin ?_ a b c
  intro s hs anti empty
  have e : ∃ n, s n = ∅ := by
    by_contra! bad
    have cl (n) := (show IsClopen (s n) from hs n).isClosed
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun n => anti n.le_succ) bad
      (cl 0).isCompact cl
    rw [empty] at h
    exact h.ne_empty rfl
  obtain ⟨n,h⟩ := e
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k l
  have hk : s k = ∅ := Set.eq_empty_of_subset_empty ((anti l).trans h.le)
  rw [hk]
  exact m.empty'.symm

theorem clopen_extension (a : Window → ℝ)
    (p : ∀ W, 0 ≤ a W) (e : a ⊤ = 1)
    (add : ∀ W V : Window, Disjoint (W : Set Bits) V →
      a (W ⊔ V) = a W + a V) :
    ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧
      ∀ W : Window, (μ (W : Set Bits)).toReal = a W := by
  classical
  let f (S : Set Bits) := if h : IsClopen S then ENNReal.ofReal (a ⟨S,h⟩) else 0
  have ev (W : Window) : f W = ENNReal.ofReal (a W) := dif_pos W.isClopen
  have z : a ⊥ = 0 := by
    have u := add ⊥ ⊥ (by simp)
    simpa using u.symm
  have zero : f ∅ = 0 := by simpa [z] using ev ⊥
  let m : AddContent ℝ≥0∞ clopenRing :=
    clopen_ring.addContent_of_union f zero (by
      intro s t hs ht d
      let W : Window := ⟨s,hs⟩
      let V : Window := ⟨t,ht⟩
      change f (↑(W ⊔ V) : Set Bits) = f W + f V
      rw [ev,ev,ev,add W V d,ENNReal.ofReal_add (p W) (p V)])
  have g (W : Window) : m W = ENNReal.ofReal (a W) := ev W
  have sub := clopen_subadditive m (by
    intro s hs
    change m (↑(⟨s,hs⟩ : Window) : Set Bits) ≠ ∞
    rw [g]
    exact ENNReal.ofReal_ne_top)
  let ν := m.measure clopen_ring.isSetSemiring clopen_generate.le sub
  have eq (W : Window) : ν W = ENNReal.ofReal (a W) :=
    (m.measure_eq clopen_ring.isSetSemiring clopen_generate sub W.isClopen).trans (g W)
  refine ⟨ν,⟨?_⟩,fun W => ?_⟩
  · simpa [e] using eq ⊤
  rw [eq,ENNReal.toReal_ofReal (p W)]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
