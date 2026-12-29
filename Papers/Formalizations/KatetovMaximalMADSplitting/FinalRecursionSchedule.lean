import Formalizations.KatetovMaximalMADSplitting.FinalRecursionCardinal

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
set_option linter.unusedSectionVars false
variable {E : SIndex → Set ℕ}

abbrev Job := Set ℕ ⊕ (ℕ → Set ℕ)
abbrev JobIndex := (𝔠 : Cardinal.{0}).ord.ToType

theorem jobs_card : #Job = (𝔠 : Cardinal.{0}) := by
  simp only [Job,Cardinal.mk_sum,Cardinal.mk_arrow,Cardinal.mk_set,Cardinal.mk_nat,
    Cardinal.lift_id,Cardinal.two_power_aleph0,Cardinal.continuum_power_aleph0]
  exact Cardinal.add_eq_self Cardinal.aleph0_le_continuum

def schedule : JobIndex ≃ Job := Classical.choice (Cardinal.eq.mp
  ((Cardinal.mk_toType _).trans ((Cardinal.card_ord _).trans jobs_card.symm)))

theorem beforeIndex_small (i : JobIndex) : #(Set.Iio i) < (𝔠 : Cardinal.{0}) := by
  have h := congrArg Ordinal.card (Ordinal.type_Iio_lt i)
  rw [Ordinal.card_type] at h
  exact h.trans_lt (Cardinal.lt_ord.mp (Ordinal.typein_lt_self i))

theorem beforeIndex_mono {i j : JobIndex} (h : i ≤ j) : #(Set.Iio i) ≤ #(Set.Iio j) :=
  mk_le_mk_of_subset (fun _ hx => hx.trans_le h)

/-- The only mathematical step inputs are the two actual positive extension
lemmas with their record freshness and cardinal increment bounds. -/
structure StepInterface (E : SIndex → Set ℕ) (addOk : Stage E → Stage E → Prop) where
  refl : ∀ a, addOk a a
  setStep : ∀ (a : Stage E) (X : Set ℕ), a.Small →
    (initialStage E).seeds ⊆ a.seeds → ¬InIdeal a.family X →
    ∃ b, a.SetStep b X ∧ addOk b a
  rowStep : ∀ (a : Stage E) (X : ℕ → Set ℕ), a.Small →
    (initialStage E).seeds ⊆ a.seeds → (∀ n, ¬InIdeal a.family (X n)) →
    ∃ b, a.RowStep b X ∧ addOk b a

/-- A recursion budget is an honest cardinal invariant, closed under the
increasing unions and one-step increments. It makes no existence assertion. -/
structure RecursionBudget (E : SIndex → Set ℕ) (addOk : Stage E → Stage E → Prop) where
  Good : JobIndex → Stage E → Prop
  small : ∀ i a, Good i a → a.Small
  initial : ∀ i, Good i (initialStage E)
  union : ∀ i [Nonempty (Set.Iio i)] (C : StageChain E (Set.Iio i)),
    (∀ j, Good j.val (C.stage j)) → Good i C.union
  step : ∀ i a b, Good i a → b.FreshExtends a → addOk b a → Good i b

def fixedBudget (E : SIndex → Set ℕ) (κ : Cardinal) (hκ : ℵ₀ ≤ κ)
    (hκc : κ < 𝔠) : RecursionBudget E (fun b a => b.CardAddedLE a κ) where
  Good i a := a.CardLE (max κ #(Set.Iio i))
  small i a h := Stage.cardLE_small h (max_lt hκc (beforeIndex_small i))
  initial i := Stage.cardLE_mono (initialStage_card E) (hκ.trans (le_max_left _ _))
  union i _ C h := C.union_cardLE (hκ.trans (le_max_left _ _)) (le_max_right _ _)
    (fun j => Stage.cardLE_mono (h j) (max_le (le_max_left _ _)
      ((beforeIndex_mono j.property.le).trans (le_max_right _ _))))
  step i a b ha _ hb := Stage.cardLE_step (hκ.trans (le_max_left _ _))
    (le_max_left _ _) ha hb

def regularBudget (E : SIndex → Set ℕ) (hc : (𝔠 : Cardinal.{0}).IsRegular) :
    RecursionBudget E (fun b a => b.CardAddedLT a 𝔠) where
  Good _ a := a.Small
  small _ _ h := h
  initial _ := Stage.cardLE_small (initialStage_card E) Cardinal.aleph0_lt_continuum
  union i _ C h := C.union_small_regular hc (beforeIndex_small i) h
  step _ _ _ ha _ hb := Stage.small_step ha hb

def JobDone (a b : Stage E) : Job → Prop
  | Sum.inl X => InIdeal a.family X ∨ a.SetStep b X
  | Sum.inr X => (∃ n, InIdeal a.family (X n)) ∨ a.RowStep b X

theorem execute_job {addOk : Stage E → Stage E → Prop} (S : StepInterface E addOk)
    (a : Stage E) (hsmall : a.Small) (hinitial : a.FreshExtends (initialStage E))
    (j : Job) : ∃ b, b.FreshExtends a ∧ addOk b a ∧ JobDone a b j := by
  have hs : (initialStage E).seeds ⊆ a.seeds := hinitial.1.choose_spec.1
  cases j with
  | inl X =>
    by_cases h : InIdeal a.family X
    · exact ⟨a,Stage.freshExtends_refl a,S.refl a,Or.inl h⟩
    · obtain ⟨b,hb,hadd⟩ := S.setStep a X hsmall hs h
      exact ⟨b,hb.1,hadd,Or.inr hb⟩
  | inr X =>
    by_cases h : ∃ n, InIdeal a.family (X n)
    · exact ⟨a,Stage.freshExtends_refl a,S.refl a,Or.inl h⟩
    · obtain ⟨b,hb,hadd⟩ := S.rowStep a X hsmall hs (fun n hn => h ⟨n,hn⟩)
      exact ⟨b,hb.1,hadd,Or.inr hb⟩

variable {addOk : Stage E → Stage E → Prop}

private def PrefixGood (B : RecursionBudget E addOk) (i : JobIndex)
    (prev : Set.Iio i → Stage E) : Prop :=
  (∀ j k, j ≤ k → (prev k).FreshExtends (prev j)) ∧
  (∀ j, (prev j).FreshExtends (initialStage E)) ∧
  (∀ j, B.Good j.val (prev j))

private def NodeSpec (B : RecursionBudget E addOk) (i : JobIndex)
    (prev : Set.Iio i → Stage E) (r : Stage E × Stage E) : Prop :=
  B.Good i r.2 ∧ r.2.FreshExtends (initialStage E) ∧
  (∀ j, r.1.FreshExtends (prev j)) ∧ r.2.FreshExtends r.1 ∧
  JobDone r.1 r.2 (schedule i)

private theorem before_exists (B : RecursionBudget E addOk) (i : JobIndex)
    (prev : Set.Iio i → Stage E) (h : PrefixGood B i prev) :
    ∃ a : Stage E, B.Good i a ∧ a.FreshExtends (initialStage E) ∧
      ∀ j, a.FreshExtends (prev j) := by
  classical
  by_cases hnonempty : Nonempty (Set.Iio i)
  · letI := hnonempty
    let C : StageChain E (Set.Iio i) := ⟨prev,h.1⟩
    obtain ⟨j⟩ := hnonempty
    exact ⟨C.union,B.union i C h.2.2,
      Stage.freshExtends_trans (h.2.1 j) (C.union_freshExtends j),
      C.union_freshExtends⟩
  · exact ⟨initialStage E,B.initial i,Stage.freshExtends_refl _,fun j =>
      False.elim (hnonempty ⟨j⟩)⟩

private theorem node_exists (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (i : JobIndex) (prev : Set.Iio i → Stage E) (h : PrefixGood B i prev) :
    ∃ r : Stage E × Stage E, NodeSpec B i prev r := by
  obtain ⟨a,ha,hi,hprev⟩ := before_exists B i prev h
  obtain ⟨b,hb,hadd,hdone⟩ := execute_job S a (B.small i a ha) hi (schedule i)
  exact ⟨(a,b),B.step i a b ha hb hadd,Stage.freshExtends_trans hi hb,hprev,hb,hdone⟩

private def runAux (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (i : JobIndex) (prev : ∀ j, j < i → Stage E × Stage E) : Stage E × Stage E := by
  classical
  exact if h : PrefixGood B i (fun j => (prev j.val j.property).2)
  then Classical.choose (node_exists S B i _ h)
  else (initialStage E,initialStage E)

/-- Genuine transfinite recursion over the continuum initial ordinal. The
fallback branch is ruled out at every stage by the following invariant. -/
def run (S : StepInterface E addOk) (B : RecursionBudget E addOk) :
    JobIndex → Stage E × Stage E :=
  wellFounded_lt.fix (runAux S B)

theorem run_spec (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (i : JobIndex) : NodeSpec B i (fun j => (run S B j.val).2) (run S B i) := by
  classical
  refine wellFounded_lt.induction (C := fun i : JobIndex =>
    NodeSpec B i (fun j => (run S B j.val).2) (run S B i)) i ?_
  intro i ih
  have hgood : PrefixGood B i (fun j => (run S B j.val).2) := by
    refine ⟨?_,fun j => (ih j.val j.property).2.1,fun j => (ih j.val j.property).1⟩
    intro j k hjk
    rcases lt_or_eq_of_le hjk with hlt|heq
    · have hk := ih k.val k.property
      exact Stage.freshExtends_trans (hk.2.2.1 ⟨j.val,hlt⟩) hk.2.2.2.1
    · subst k
      exact Stage.freshExtends_refl _
  have heq : run S B i = Classical.choose (node_exists S B i _ hgood) := by
    unfold run
    rw [WellFounded.fix_eq]
    unfold runAux
    exact dif_pos hgood
  rw [heq]
  exact Classical.choose_spec (node_exists S B i _ hgood)

/-- The final increasing union, with the initial seeds and all processed jobs. -/
def finalChain (S : StepInterface E addOk) (B : RecursionBudget E addOk) :
    StageChain E JobIndex where
  stage i := (run S B i).2
  mono i j h := by
    rcases lt_or_eq_of_le h with h|rfl
    · have hj := run_spec S B j
      exact Stage.freshExtends_trans (hj.2.2.1 ⟨i,h⟩) hj.2.2.2.1
    · exact Stage.freshExtends_refl _

instance : Nonempty JobIndex := Ordinal.nonempty_toType_iff.mpr (by
  intro h
  have he := congrArg Ordinal.card h
  rw [Cardinal.card_ord,Ordinal.card_zero] at he
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (he ▸ (zero_le : (0 : Cardinal.{0}) ≤ ℵ₀)))

def finalStage (S : StepInterface E addOk) (B : RecursionBudget E addOk) : Stage E :=
  (finalChain S B).union

theorem finalStage_extends_after (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (i : JobIndex) : (finalStage S B).Extends (run S B i).2 :=
  (finalChain S B).union_extends i

theorem finalStage_extends_before (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (i : JobIndex) : (finalStage S B).Extends (run S B i).1 :=
  Stage.extends_trans (run_spec S B i).2.2.2.1.1 (finalStage_extends_after S B i)

theorem finalStage_extends_initial (S : StepInterface E addOk) (B : RecursionBudget E addOk) :
    (finalStage S B).Extends (initialStage E) := by
  obtain ⟨i⟩ : Nonempty JobIndex := inferInstance
  exact Stage.extends_trans (run_spec S B i).2.1.1 (finalStage_extends_after S B i)

theorem final_setStep (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (X : Set ℕ) (hX : ¬InIdeal (finalStage S B).family X) :
    (run S B (schedule.symm (Sum.inl X))).1.SetStep
      (run S B (schedule.symm (Sum.inl X))).2 X := by
  let i := schedule.symm (Sum.inl X)
  have h := (run_spec S B i).2.2.2.2
  have hj : schedule i = Sum.inl X := schedule.apply_symm_apply _
  rw [hj] at h
  exact h.resolve_left (fun ha => hX (Stage.ideal_mono (finalStage_extends_before S B i) ha))

theorem final_rowStep (S : StepInterface E addOk) (B : RecursionBudget E addOk)
    (X : ℕ → Set ℕ) (hX : ∀ n, ¬InIdeal (finalStage S B).family (X n)) :
    (run S B (schedule.symm (Sum.inr X))).1.RowStep
      (run S B (schedule.symm (Sum.inr X))).2 X := by
  let i := schedule.symm (Sum.inr X)
  have h := (run_spec S B i).2.2.2.2
  have hj : schedule i = Sum.inr X := schedule.apply_symm_apply _
  rw [hj] at h
  exact h.resolve_left (fun ⟨n,hn⟩ => hX n (Stage.ideal_mono (finalStage_extends_before S B i) hn))

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
