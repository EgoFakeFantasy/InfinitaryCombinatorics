import InfinitaryCombinatorics.MAD.EDCoherence

/-! Horowitz–Shelah's existence theorem for a Borel maximal eventually
different family in Baire space (arXiv:1605.07123, Theorem 1).
We use the terminal-node construction of Schrittesser, §§2–3.
Borelness here means membership in the ordinary Borel sigma algebra;
no effective complexity or choice-free assertion is made. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Invariants Cardinal
namespace BorelMED
noncomputable section
open scoped Classical

/-- Change a code only on the terminal addresses and only when there
are infinitely many of them. Every even address still reads the code. -/
def modify (f : Seq) (n : ℕ) :=
  if (tips f).Infinite ∧ n ∈ tips f then f n else code f n

variable {f g : Seq}

theorem modify_even (f : Seq) (i : ℕ) : modify f (2*i) = code f (2*i) :=
  if_neg (fun h => even_free f i h.2.1)

theorem modify_injective : Function.Injective modify := by
  intro f g he
  funext i
  have eq := (modify_even f (i+1)).symm.trans
    ((congrFun he (2*(i+1))).trans (modify_even g _))
  exact code_eq.mp eq i (by omega)

theorem modify_ed (ne : f ≠ g) : ED (modify f) (modify g) := by
  have small := ((slots_ad ne).union (code_ed ne)).union
    ((tip_agreement f g).finite.union (tip_agreement g f).finite)
  apply small.subset
  intro n he
  change modify f n = modify g n at he
  unfold modify at he
  split at he <;> rename_i hf <;> split at he <;> rename_i hg
  · exact Or.inl (Or.inl ⟨hf.2.1,hg.2.1⟩)
  · exact Or.inr (Or.inl ⟨hf.2,he⟩)
  · exact Or.inr (Or.inr ⟨hg.2,he.symm⟩)
  exact Or.inl (Or.inr he)

/-- The tangled case agrees on the tips. Otherwise use the branch
through the tail, discarding only the common addresses. -/
theorem spanned (f : Seq) : ∃ g : Seq, ¬ ED f (modify g) := by
  by_cases h : (tips f).Infinite
  · exact ⟨f,fun small => h (small.subset fun n hn => (if_pos ⟨h,hn⟩).symm)⟩
  obtain ⟨g,hi⟩ := untangled (not_infinite.mp h)
  refine ⟨g,fun sm => ?_⟩
  by_cases he : f = g
  · subst g
    exact hi (sm.subset fun n hn => hn.2.trans (if_neg fun a => h a.1).symm)
  apply hi.diff (slots_ad he)
  apply sm.subset
  intro n hn
  have out : ¬ ((tips g).Infinite ∧ n ∈ tips g) := fun a => hn.2 ⟨hn.1.1,a.2.1⟩
  exact hn.1.2.trans (if_neg out).symm

theorem maximal : MaximalED (range modify) := by
  constructor
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ ne
    exact modify_ed (fun e => ne (congrArg modify e))
  intro f
  obtain ⟨g,hg⟩ := spanned f
  exact ⟨_,mem_range_self g,hg⟩

theorem continuous_code (n : ℕ) : Continuous (fun f : Seq => code f n) := by
  have h : Continuous (fun f : Seq => fun i : Fin n => f i.val) :=
    continuous_pi fun i => continuous_apply _
  exact (continuous_of_discreteTopology (f := enc n)).comp h

theorem measurable_slots (n : ℕ) : MeasurableSet {f : Seq | n ∈ slots f} := by
  simp only [slots,mem_range,setOf_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_eq_fun ?_ measurable_const
  exact (measurable_of_countable (fun m : ℕ => 2 * Nat.pair i m + 1)).comp
    (continuous_code i).measurable

theorem measurable_step (n m : ℕ) : MeasurableSet {f : Seq | step f n m} := by
  let T := {p : ℕ × ℕ | n < m ∧ ∃ g : Seq, code g n = p.1 ∧ code g m = p.2}
  have h : Measurable (fun f : Seq => (f n,f m)) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply m)
  exact h (Set.to_countable T).measurableSet

theorem measurable_tips (n : ℕ) : MeasurableSet {f : Seq | n ∈ tips f} := by
  change MeasurableSet ({f : Seq | n ∈ slots f} ∩ {f : Seq | ∃ m ∈ slots f, step f n m}ᶜ)
  apply (measurable_slots n).inter
  apply MeasurableSet.compl
  change MeasurableSet {f : Seq | ∃ m ∈ slots f, step f n m}
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun m => (measurable_slots m).inter (measurable_step _ _)

theorem measurable_tangled : MeasurableSet {f : Seq | (tips f).Infinite} := by
  have eq : {f : Seq | (tips f).Infinite} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋃ _ : n ≤ m, {f : Seq | m ∈ tips f} := by
    ext f
    constructor
    · intro h
      refine mem_iInter.mpr fun n => ?_
      obtain ⟨m,hm,hn⟩ := infinite_tail_point h n
      exact mem_iUnion₂.mpr ⟨m,hn,hm⟩
    intro h small
    obtain ⟨k,hk⟩ := small.bddAbove
    obtain ⟨m,le,hm⟩ := mem_iUnion₂.mp (mem_iInter.mp h (k+1))
    exact (Nat.not_succ_le_self k) (le.trans (hk hm))
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurable_tips _

theorem measurable_modify : Measurable modify := by
  refine Measurable.of_eval fun n => ?_
  exact Measurable.ite (measurable_tangled.inter (measurable_tips n))
    (measurable_pi_apply n) (continuous_code n).measurable

/-- The real input is recovered from the unmodified even slots, so
Lusin–Souslin applies to the actual image, not only its projection. -/
theorem measurable_family : MeasurableSet (range modify) := by
  simpa only [image_univ] using
    MeasurableSet.univ.image_of_measurable_injOn measurable_modify modify_injective.injOn

theorem size : #(range modify) = 𝔠 := by
  simpa only [Seq,mk_arrow,lift_id,mk_nat,aleph0_power_aleph0] using
    mk_range_eq_of_injective modify_injective

end
end BorelMED

theorem exists_borel_maximalED :
    ∃ F : Set (ℕ → ℕ), MaximalED F ∧ MeasurableSet F ∧ #F = 𝔠 :=
  ⟨_,BorelMED.maximal,BorelMED.measurable_family,BorelMED.size⟩

end InfinitaryCombinatorics.MADTheory
