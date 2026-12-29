import InfinitaryCombinatorics.Filters.FrechetClassification
import InfinitaryCombinatorics.MAD.PositiveExhaustion
import InfinitaryCombinatorics.MAD.AnalyticPositiveTrees

/-! A row ideal has positive pseudointersections exactly when only
finitely many rows are infinite. In the Fréchet exhaustion case, this
identifies the Fσ alternative in the classification. -/

namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal
open scoped ENNReal

/-- A countable basis for inclusion presents the ideal as a countable
union of closed hereditary families, even without admissibility. -/
theorem fsigma_of_countablyGenerated {J : SetIdeal ℕ} (h : J.dual.IsCountablyGenerated) :
    FSigma J := by
  obtain ⟨B,ct,sm,cof⟩ := basis_countable_iff.mp h
  obtain ⟨b,hb,_⟩ := cof ∅ J.empty_small
  obtain ⟨u,eu⟩ := ct.exists_eq_range ⟨b,hb⟩
  refine ⟨fun n => ⋂ i ∈ (u n)ᶜ, {x : ℕ → Bool | x i ≠ true},?_,?_⟩
  · intro n
    refine isClosed_biInter fun i _ => ?_
    exact (isClosed_discrete {b : Bool | b ≠ true}).preimage
      (continuous_apply (A := fun _ : ℕ => Bool) i)
  · ext x
    rw [mem_iUnion]
    change J.Small (fun i => x i = true) ↔ _
    constructor
    · intro hx
      obtain ⟨a,ha,sub⟩ := cof {i | x i = true} hx
      obtain ⟨n,rfl⟩ := show a ∈ range u from eu ▸ ha
      exact ⟨n,mem_iInter₂.mpr fun i hi h => hi (sub h)⟩
    · rintro ⟨n,hn⟩
      exact J.subset_small (sm _ (eu.symm ▸ mem_range_self n)) fun i hi =>
        of_not_not fun h => mem_iInter₂.mp hn i h hi

theorem finiteSet_localize_countablyGenerated (a : Set ℕ) :
    (dual ((finiteSet ℕ).localize (· ∈ a))).IsCountablyGenerated := by
  apply basis_countable_iff.mpr
  refine ⟨range (fun n : ℕ => aᶜ ∪ Iio n),countable_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (finite_lt_nat n).subset fun _ h => h.1.resolve_left (not_not.mpr h.2)
  · intro s hs
    obtain ⟨b,hb⟩ := (show (s ∩ a).Finite from hs).bddAbove
    exact ⟨_,mem_range_self (b+1),fun i hi => or_iff_not_imp_left.mpr fun h =>
      Nat.lt_succ_of_le (hb ⟨hi,of_not_not h⟩)⟩

theorem finiteSet_localize_fsigma (a : Set ℕ) :
    FSigma ((finiteSet ℕ).localize (· ∈ a)) :=
  fsigma_of_countablyGenerated (finiteSet_localize_countablyGenerated a)

variable {r : ℕ → ℕ}

/-- If infinitely many rows are infinite, the decreasing sequence of
row tails is positive but any pseudointersection is finite on every row. -/
theorem finite_infiniteRowIndices_of_pPlus (hp : PositivePseudointersections (finiteByRows r)) :
    (infiniteRowIndices r).Finite := by
  by_contra hi
  change (infiniteRowIndices r).Infinite at hi
  let A (n : ℕ) := {i | n ≤ r i}
  have ha : Antitone A := fun _ _ h _ hi => h.trans hi
  have hpos (n : ℕ) : Positive (finiteByRows r) (A n) := by
    obtain ⟨k,hk,hn⟩ := Invariants.infinite_tail_point hi n
    intro hs
    apply (show {i | r i = k}.Infinite from hk)
    apply (hs k).subset
    intro i he
    exact ⟨le_trans hn (le_of_eq (Eq.symm he)),he⟩
  obtain ⟨s,hs,hsub⟩ := hp A ha hpos
  apply hs
  intro n
  apply (hsub (n+1)).subset
  rintro i ⟨his,he⟩
  exact ⟨his,fun h => (Nat.not_succ_le_self n) (le_trans h he.le)⟩

theorem finiteByRows_fsigma_iff :
    FSigma (finiteByRows r) ↔ (infiniteRowIndices r).Finite := by
  refine ⟨fun h => finite_infiniteRowIndices_of_pPlus h.positivePseudointersections,?_⟩
  intro hf
  rw [finiteByRows_eq_localize hf]
  exact finiteSet_localize_fsigma _

theorem finiteByRows_pPlus_iff :
    PositivePseudointersections (finiteByRows r) ↔ (infiniteRowIndices r).Finite :=
  ⟨finite_infiniteRowIndices_of_pPlus,fun hf =>
    (finiteByRows_fsigma_iff.mpr hf).positivePseudointersections⟩

/-- Pull back the row coordinate along the actual bijection. This also
rules out overlap between the two alternatives of the classification. -/
theorem not_fsigma_of_equiv_product {J : SetIdeal ℕ} (e : ℕ ≃ ℕ × ℕ)
    (he : J.pushforward e = product (emptyOnly ℕ) (finiteSet ℕ)) : ¬ FSigma J := by
  let q (i : ℕ) := (e i).1
  have eq : J = finiteByRows q := by
    have hp : J.pushforward e = (finiteByRows q).pushforward e :=
      he.trans (finiteByRows_pushforward e (fun _ => rfl)).symm
    apply PcfProject.Ideal.ext
    intro s
    have h : J.Small (fun i => s (e.symm (e i))) ↔
        (finiteByRows q).Small (fun i => s (e.symm (e i))) :=
      iff_of_eq (congrArg (fun K : SetIdeal (ℕ × ℕ) => K.Small (fun p => s (e.symm p))) hp)
    simpa only [e.symm_apply_apply] using h
  rw [eq,finiteByRows_fsigma_iff]
  apply (infinite_univ : (univ : Set ℕ).Infinite).mono
  intro n _
  refine infinite_of_injective_forall_mem (f := fun m : ℕ => e.symm (n,m))
    (fun _ _ h => congrArg Prod.snd (e.symm.injective h)) ?_
  intro m
  change (e (e.symm (n,m))).1 = n
  rw [e.apply_symm_apply]

namespace IsSubmeasure
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

theorem frechet_exh_fsigma_iff (hl : LowerSC φ) (hf : Frechet h.exh) :
    FSigma h.exh ↔ (infiniteRowIndices (singletonRow φ)).Finite := by
  rw [(h.frechet_exh_iff_eq_singletonRows hl).mp hf]
  exact finiteByRows_fsigma_iff

theorem frechet_exh_fsigma_iff_localize (hl : LowerSC φ) (hf : Frechet h.exh) :
    FSigma h.exh ↔ ∃ a : Set ℕ, h.exh = (finiteSet ℕ).localize (· ∈ a) := by
  constructor
  · intro hs
    exact ⟨_,((h.frechet_exh_iff_eq_singletonRows hl).mp hf).trans
      (finiteByRows_eq_localize ((h.frechet_exh_fsigma_iff hl hf).mp hs))⟩
  · rintro ⟨a,ha⟩
    rw [ha]
    exact finiteSet_localize_fsigma a

theorem frechet_exh_countablyGenerated_iff_fsigma (hl : LowerSC φ) (hf : Frechet h.exh) :
    h.exh.dual.IsCountablyGenerated ↔ FSigma h.exh := by
  refine ⟨fsigma_of_countablyGenerated,fun hs => ?_⟩
  obtain ⟨a,ha⟩ := (h.frechet_exh_fsigma_iff_localize hl hf).mp hs
  rw [ha]
  exact finiteSet_localize_countablyGenerated a

theorem frechet_exh_positiveTrees_iff_fsigma (hl : LowerSC φ) (hf : Frechet h.exh)
    (ha : Admissible h.exh) : PositiveTrees h.exh ↔ FSigma h.exh :=
  (analytic_positiveTrees_iff ha (h.exh_analytic_pIdeal hl).1).trans
    (h.frechet_exh_countablyGenerated_iff_fsigma hl hf)

theorem frechet_exh_finSelective_iff_fsigma (hl : LowerSC φ) (hf : Frechet h.exh)
    (ha : Admissible h.exh) : FinSelective h.exh ↔ FSigma h.exh :=
  (analytic_finSelective_iff ha (h.exh_analytic_pIdeal hl).1).trans
    (h.frechet_exh_countablyGenerated_iff_fsigma hl hf)

theorem frechet_exh_not_fsigma_iff_equiv_product (hl : LowerSC φ) (hf : Frechet h.exh) :
    ¬ FSigma h.exh ↔
    ∃ e : ℕ ≃ ℕ × ℕ, h.exh.pushforward e = product (emptyOnly ℕ) (finiteSet ℕ) :=
  ⟨fun hs => (h.frechet_exh_classification hl hf).resolve_left
    (mt (h.frechet_exh_fsigma_iff_localize hl hf).mpr hs),
    fun ⟨e,he⟩ => not_fsigma_of_equiv_product e he⟩

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
