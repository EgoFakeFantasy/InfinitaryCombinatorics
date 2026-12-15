import InfinitaryCombinatorics.MAD.ShelahSteprans
import InfinitaryCombinatorics.Forcing.RandomBounding
import InfinitaryCombinatorics.Forcing.CohenTight
import InfinitaryCombinatorics.Forcing.MadNames

/-!
# Shelah–Steprāns ideals in finite measure algebras

The random part of Brendle–Guzmán–Hrušák–Raghavan (arXiv:2206.14936,
Proposition 30(3)) for the Shelah–Steprāns hypothesis. We give a direct
finite-measure proof using the repository's Boolean names and finite cuts.
All countably many positive names have *one ground small set* meeting
each of them infinitely often below the original Boolean condition.

For families, the Cohen case is also obtained from the existing tight
preservation theorem. No CH, size restriction on the family, determinacy,
or separability assumption on the measure space is used.
-/

namespace InfinitaryCombinatorics.Forcing
open Set MADTheory
variable {A : Set (Set ℕ)}

namespace Random
open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {p : Completion (Poset μ)} {J : SetIdeal ℕ}

/-- A finite tail hit, with an absolute measure budget for the failure
inside p. We keep its representative exception set outside the algebra. -/
def hitTests (p : Completion (Poset μ)) (v : ℕ → Completion (Poset μ)) (k : ℕ)
    (ε : ℝ≥0∞) : Set (Set ℕ) :=
  {s | s.Finite ∧ s.Nonempty ∧ (∀ i ∈ s, k ≤ i) ∧
    ∃ E : Set X, MeasurableSet E ∧ μ E < ε ∧
      p ⊓ value μ Eᶜ ≤ ⨆ i ∈ s, v i}

variable [IsFiniteMeasure μ]

/-- Having infinitely many points outside each old small set makes
every tail test positive for the finite-set lift of J. -/
theorem hitTests_positive (v : ℕ → Completion (Poset μ)) (hp : p ≠ ⊥)
    (hv : ∀ b : Set ℕ, J.Small (· ∈ b) → p ≤ meetValue v bᶜ)
    (k : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) : J.FinPositive (hitTests p v k ε) := by
  classical
  refine ⟨fun _ hs => ⟨hs.1,hs.2.1⟩,fun b hb => ?_⟩
  have tail : p ≤ ⨆ i ≥ k, (v ⊓ checkSubset _ bᶜ) i :=
    (hv _ hb).trans (iInf_le _ k)
  obtain ⟨j,hj⟩ := compatible_piece hp tail
  rw [inf_iSup_eq] at hj
  obtain ⟨kj,hj'⟩ := positive_join hj
  have hjb : j ∉ b := by
    intro h
    apply hj'
    simp [checkSubset,h]
    exact bot_unique (inf_le_right.trans inf_le_right)
  -- Pad by pᶜ so that the full sequence covers the top element.
  let u (i : ℕ) := pᶜ ⊔ if k ≤ i ∧ i ∉ b then v i else ⊥
  have ht : (⨆ i, u i) = ⊤ := by
    refine top_unique (compl_sup_eq_top.symm.le.trans
      (sup_le (le_iSup_of_le 0 le_sup_left) (tail.trans ?_)))
    refine iSup_le fun i => iSup_le fun hi => le_iSup_of_le i ?_
    by_cases he : i ∈ b
    · simp [checkSubset,he]
      exact inf_le_right.trans bot_le
    · simp [checkSubset,he,u,hi]
      exact inf_le_left.trans le_sup_right
  obtain ⟨m,E,hE,he,hcut⟩ := finite_cut u ht hε
  let s := {i : ℕ | i ≤ max m j ∧ k ≤ i ∧ i ∉ b}
  refine ⟨s,⟨(finite_le_nat _).subset (fun _ h => h.1),⟨j,le_max_right _ _,kj,hjb⟩,
    fun _ h => h.2.1,E,hE,he,?_⟩,disjoint_left.mpr (fun _ h => h.2.2)⟩
  refine (inf_le_inf_left p hcut).trans ?_
  rw [event,inf_iSup_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hi => ?_
  by_cases h : k ≤ i ∧ i ∉ b
  · refine le_iSup_of_le i (le_iSup_of_le (show i ∈ s from ⟨hi.trans (le_max_left _ _),h⟩) ?_)
    simp [u,h,inf_sup_left]
  · simp [u,h]

omit [IsFiniteMeasure μ] in
/-- If the same set contains witnesses for all tail and error budgets
then there is no positive cone below p on which it is missed. -/
theorem meetValue_of_hitTests {v : ℕ → Completion (Poset μ)} {b : Set ℕ}
    (h : ∀ k n : ℕ, ∃ s ∈ hitTests p v k (2⁻¹ ^ n), s ⊆ b) :
    p ≤ meetValue v b := by
  refine le_iInf fun k => ?_
  let d := ⨆ i ≥ k, (v ⊓ checkSubset _ b) i
  change p ≤ d
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (cone_dense.detect ?_))).trans_eq (compl_compl _)
  rintro _ ⟨q,rfl⟩ hq
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_two_pow_lt q.property.2
  obtain ⟨s,⟨_,_,hk,E,hE,he,hcut⟩,hb⟩ := h k n
  have bound : (⨆ i ∈ s, v i) ≤ d := by
    refine iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (hk i hi) ?_)
    simp [checkSubset,hb hi]
    exact le_inf le_rfl le_top
  have le : cone q ≤ value μ E := by
    refine (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)).trans_eq (compl_compl _)
    rw [← value_compl hE]
    exact bot_unique ((le_inf
      ((inf_le_inf_right _ (hq.trans inf_le_left)).trans (hcut.trans bound))
      (inf_le_left.trans (hq.trans inf_le_right))).trans inf_compl_eq_bot.le)
  have hz := (value_le q.property.1 hE).mp ((value_cone q).le.trans le)
  have hm := measure_diff_add_inter (μ := μ) q.val hE
  rw [hz,zero_add] at hm
  exact (he.trans hn).not_ge (hm.ge.trans (measure_mono inter_subset_right))

/-- One old small set for *every* name in a countable list. The original
condition is not strengthened; the conclusion is not merely positive probability. -/
theorem simultaneous_small {ι : Type*} [Countable ι] (h : J.ShelahSteprans)
    (v : ι → ℕ → Completion (Poset μ)) (hp : p ≠ ⊥)
    (hv : ∀ i, ∀ b : Set ℕ, J.Small (· ∈ b) → p ≤ meetValue (v i) bᶜ) :
    ∃ b : Set ℕ, J.Small (· ∈ b) ∧ ∀ i, p ≤ meetValue (v i) b := by
  let F (a : ι × ℕ × ℕ) := hitTests p (v a.1) a.2.1 (2⁻¹ ^ a.2.2)
  have hf (a : ι × ℕ × ℕ) : J.FinPositive (F a) :=
    hitTests_positive _ hp (hv a.1) _ (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _)
  obtain ⟨b,hb,he⟩ := h.select F hf
  exact ⟨b,hb,fun i => meetValue_of_hitTests fun k n => he (i,k,n)⟩

/-- No nonzero condition can force an infinite set orthogonal to every old
small set. This is the ideal version and does not require a MAD presentation. -/
theorem no_orthogonal (h : J.ShelahSteprans) {v : ℕ → Completion (Poset μ)}
    (hv : p ≤ infiniteValue v) (ho : ∀ b : Set ℕ, J.Small (· ∈ b) → p ≤ finiteOn v b) :
    p = ⊥ := by
  by_contra hp
  have pos (b : Set ℕ) (hb : J.Small (· ∈ b)) : p ≤ meetValue v bᶜ := by
    have miss := ho b hb
    rw [finiteOn_eq] at miss
    have e : meetValue v b ⊔ meetValue v bᶜ = infiniteValue v := by
      rw [← meetValue_union,union_compl_self]
      have all : checkSubset (Completion (Poset μ)) Set.univ = ⊤ := by
        funext n
        simp [checkSubset]
      rw [meetValue,all,inf_top_eq]
    have he := hv.trans_eq e.symm
    exact (le_inf miss he).trans (by rw [inf_sup_left,compl_inf_eq_bot,bot_sup_eq]; exact inf_le_right)
  obtain ⟨b,hb,hh⟩ := simultaneous_small h (fun _ : Unit => v) hp (fun _ => pos)
  exact hp (bot_unique ((le_inf (hh ()) ((ho _ hb).trans_eq (finiteOn_eq _ _))).trans
    inf_compl_eq_bot.le))

/-- Exact specialization to the project's existing positivity and SS predicates. -/
theorem tight_of_ss (h : SS A) (v : ℕ → ℕ → Completion (Poset μ)) (hp : p ≠ ⊥)
    (hv : ∀ i, PositiveBelow A p (v i)) :
    ∃ b, InIdeal A b ∧ ∀ i, p ≤ meetValue (v i) b :=
  simultaneous_small (ss_iff_generated.mp h) v hp hv

theorem mad_below_of_ss (h : SS A) {v : ℕ → Completion (Poset μ)}
    (hv : p ≤ infiniteValue v) (ho : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ :=
  no_orthogonal (ss_iff_generated.mp h) hv (fun _ hb => finiteOn_ideal hb ho)

theorem preserves_mad (h : SS A) {v : ℕ → Completion (Poset μ)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  mad_below_of_ss h (le_top.trans_eq (infiniteValue_iff.mpr hv).symm)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

/-- Ground AD and maximality in the exact two clauses used by MADValue.
This does not make any claim about minimal cardinality in the extension. -/
theorem ground_mad_of_ss (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (ha : R0.AlmostDisjoint A) (h : SS A) :
    ADNames (fun a : A => checkSubset (Completion (Poset μ)) a.val) ∧
    ∀ v : ℕ → Completion (Poset μ), InfiniteName v →
      (⨅ a : A, (infiniteValue (v ⊓ checkSubset _ a.val))ᶜ) = ⊥ := by
  letI : Nonempty (Poset μ) := ⟨⟨_,MeasurableSet.univ,NeZero.ne (μ Set.univ)⟩⟩
  refine ⟨ground_ad ha.2,fun v hv => ?_⟩
  simpa only [finiteOn_eq,meetValue] using preserves_mad h hv

end Random

/-- The Cohen part of the same assertion, through the existing tight theorem. -/
theorem Cohen.preserves_ss_mad {I : Type} (ha : R0.AlmostDisjoint A) (h : SS A)
    {v : ℕ → Completion (Cohen.Poset I)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ := Cohen.preserves_mad (h.tight ha) hv

end InfinitaryCombinatorics.Forcing
