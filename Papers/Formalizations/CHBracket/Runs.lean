import Formalizations.CHBracket.JointPlan

/-!
# Protection on intervals of a countable history

A listing can come from an earlier condition than the left endpoint
of an interval. This distinction is useful when a particular member
of the support first receives a large listing index at a later stage.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

open Schedule Plan
variable {goal η : OmegaOne}

theorem listing_same {p q : Full E} (e : p.supp = q.supp) (n : ℕ) :
    p.listing n = q.listing n := by
  cases p; cases q; cases e; rfl

def Protected (goal i j : OmegaOne) (m : ℕ) :=
  ∀ k : OmegaOne, i < k → k ≤ j → m ≤ Schedule.rank goal k

def ProtectedBefore (goal i j : OmegaOne) (m : ℕ) :=
  ∀ k : OmegaOne, i < k → k < j → m ≤ Schedule.rank goal k

theorem ProtectedBefore.to_stage {i : OmegaOne} {n : ℕ} (h : ProtectedBefore goal i η n)
    (j : Iio η) : Protected goal i j.val n := fun k e u =>
  h k e (lt_of_le_of_lt u (mem_Iio.mp j.property))

structure Run (goal : OmegaOne) {η : OmegaOne} (F : Past η (Full E)) : Prop where
  desc : Antitone F
  keep : ∀ i j k, i ≤ j → j ≤ k → ∀ m, Schedule.rank goal i.val ≤ m →
    Protected goal j.val k.val m → Pure ((F i).listing m,m) (F j) (F k)

variable [Nonempty (Iio η)]

theorem after_exceptions (le : η ≤ goal) (i : Iio η) (m : ℕ) :
    ∃ j ≥ i, ∀ k : Iio η, j ≤ k → Protected goal j.val k.val m := by
  obtain ⟨j,h⟩ := (finite_stages goal η m).exists_le
  refine ⟨max i j,le_max_left _ _,fun k _ l gt lk => le_of_not_gt fun small => ?_⟩
  have t := lt_of_le_of_lt lk (mem_Iio.mp k.property)
  have u : (⟨l,t⟩ : Iio η) ≤ j := h _ ⟨t.trans_le le,small.le⟩
  exact gt.not_ge (le_trans (show l ≤ j.val from u)
    (show j.val ≤ (max i j).val from le_max_right i j))

omit [LinearOrder Λ] in
theorem local_protection {F : Iio η → A Λ → Full E} (le : η ≤ goal)
    (v : ∀ j, Varying (F j)) (run : ∀ x, Run goal (fun i => F i x))
    (used : ∀ i, Flat fun x => ∃ j, i ∈ (F j x).supp)
    (x : A Λ) (i : Γ) (n : ℕ) :
    ∃ j : Iio η, ∀ᶠ y in 𝓝 x, ∀ᶠ k in atTop, Pure ({i},n) (F j y) (F k y) := by
  by_cases appears : ∃ t, i ∈ (F t x).supp
  · obtain ⟨t,ht⟩ := appears
    obtain ⟨r,hr⟩ := (F t x).listed ht
    let m := max (Schedule.rank goal t.val) (max r n)
    obtain ⟨j,tj,ok⟩ := after_exceptions le t m
    refine ⟨j,?_⟩
    filter_upwards [(v t).supp x] with y e
    filter_upwards [eventually_ge_atTop j] with k l
    have prot := (run y).keep t j k tj l m (le_max_left _ _) (ok k l)
    refine prot.reduce (Finset.singleton_subset_iff.mpr ?_) ((le_max_right _ _).trans (le_max_right _ _))
    change i ∈ (F t y).listing m
    rw [listing_same e]
    exact (F t x).lists ((le_max_left _ _).trans (le_max_right _ _)) hr
  let j : Iio η := Classical.arbitrary _
  refine ⟨j,?_⟩
  filter_upwards [used i x] with y e
  filter_upwards [eventually_ge_atTop j] with k l
  have no : i ∉ (F k y).supp := fun h => appears (Eq.mp e ⟨k,h⟩)
  refine ⟨(run y).desc l,fun z u hu => ?_⟩
  have eq : u = i := Finset.mem_singleton.mp hu
  subst u
  rw [pull_fixed _ no]

theorem run_fusion [WellFoundedLT Γ] [WellFoundedLT Λ] [OrderBot Λ]
    (p : Full D) (le : η ≤ goal) {F : Iio η → A Λ → Full E}
    (v : ∀ i, Varying (F i)) (run : ∀ x, Run goal (fun i => F i x)) :
    ∃ r : Family D E ⊤, ∃ l : r.base ≤ p,
      (∀ R : Restriction E, (∀ x j, R.Holds (F j x)) → ∀ x, R.Holds (r.tail x)) ∧
      ∀ x (q : Full E) g,
      (∀ᶠ i in atTop, Pure g q (F i (pull l x))) → Pure g q (r.tail x) := by
  have : Countable (Iio η) := (pred_countable η).to_subtype
  obtain ⟨a,k,used,dom⟩ := stabilize p v
  let W (i) := F i ∘ pull k
  have change (i) : Varying (W i) := (v i).compose (tri_pull k).cont
  have runs (x) : Run goal (fun i => W i x) := run _
  have loc := local_protection le change runs used
  let Z (x) : Sequence (Iio η) E :=
    ⟨fun i => W i x,(runs x).desc,fun i n => by
      obtain ⟨j,e⟩ := loc x i n
      exact ⟨W j x,e.self_of_nhds⟩⟩
  obtain ⟨r,h,d,u⟩ := Sequence.joint_fusion Z a change loc dom
  refine ⟨r,h.le.trans k,fun R b => d R (fun x i => b (pull k x) i),fun x q g e => u x q g ?_⟩
  rw [Family.pull_eq h _ k x] at e
  exact e

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
