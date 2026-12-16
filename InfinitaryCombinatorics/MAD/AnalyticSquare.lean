import InfinitaryCombinatorics.MAD.LaflammeFusion

/-!
# The analytic positive-set test for the Fubini square

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Theorem 14.
Rather than import full Borel determinacy, use the analytic dichotomy of
Miller (arXiv:1204.5198, Theorem 8) in its finite-block specialization.
The game sees a covering trace, not a requirement to enumerate the
parameterized set in order.
-/

namespace InfinitaryCombinatorics
open Set Filter Topology MeasureTheory
namespace SetIdeal.Laflamme
variable {J : SetIdeal ℕ} {f : Param}

private def acc : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | s :: l => s ∪ acc l

private theorem start (hj : Admissible J) (hp : WeakPIdeal J)
    (hr : range f = (codes J)ᶜ) : Rich J f [] ∅ := by
  classical
  intro g
  have lose := not_first_of_weakP hj hp
  unfold FirstWins at lose
  push Not at lose
  obtain ⟨y,hdis,hy⟩ := lose (fun l => g l.length (acc l))
  let a (n : ℕ) := acc (past y n)
  have grow (n : ℕ) : a (n+1) = y n ∪ a n := rfl
  have hm : Monotone a := monotone_nat_of_le_succ fun n => by
    rw [grow]
    exact Finset.subset_union_right
  refine ⟨a,⟨rfl,hm,?_⟩,?_⟩
  · intro n
    have hd := hdis n
    rw [past_length] at hd
    rw [grow,Finset.coe_union]
    exact hd.mono_left fun _ h => h.1.resolve_right h.2
  · let X := ⋃ n, (y n : Set ℕ)
    let z (i : ℕ) := decide (i ∈ X)
    have eq : {i | z i = true} = X := by ext; simp [z]
    have hx : z ∈ range f := by
      rw [hr]
      change ¬ J.Small (· ∈ {i | z i = true})
      rwa [eq]
    obtain ⟨w,hw⟩ := hx
    refine ⟨w,rfl,?_⟩
    rw [hw,eq]
    refine iUnion_subset fun n => Subset.trans ?_ (subset_iUnion _ (n+1))
    rw [grow,Finset.coe_union]
    exact subset_union_left

private theorem digit {x y : ℕ → ℕ} {m : ℕ} (h : past x m = past y m)
    (i : ℕ) (hi : i < m) : x i = y i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hh := List.cons.inj h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h'
    · exact hh.1
    · exact ih hh.2 h'

/-- Richness supplies a witness *with a specified bit already covered*
by forbidding that coordinate at every future move. -/
private theorem bit {t : List ℕ} {b : Finset ℕ} (h : Rich J f t b)
    (hj : Admissible J) (i : ℕ) :
    ∃ y : ℕ → ℕ, past y t.length = t ∧ (f y i = true → i ∈ b) := by
  obtain ⟨a,⟨h₀,_,hd⟩,y,hy,hs⟩ := h (fun _ _ => ⟨_,hj.2 i⟩)
  refine ⟨y,hy,fun hi => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hi)
  have he (k : ℕ) (hk : i ∈ a k) : i ∈ b := by
    induction k with
    | zero => rwa [h₀] at hk
    | succ k ih =>
      apply ih
      by_contra hn'
      exact Set.disjoint_left.mp (hd k) ⟨hk,hn'⟩ rfl
  exact he _ hn

/-- One small set pays for every history, and hence for one entire Baire
parameter, not just its individual approximations. -/
theorem not_ss_of_weakP (hj : Admissible J) (hp : WeakPIdeal J)
    (ha : AnalyticSet (codes J)ᶜ) : ¬ ShelahSteprans J := by
  classical
  intro hs
  rw [AnalyticSet] at ha
  rcases ha with he | ⟨f,hf,hr⟩
  · have hm : (fun _ : ℕ => true) ∈ (codes J)ᶜ :=
      fun h => hj.1 (J.subset_small h (fun _ _ => rfl))
    rw [he] at hm
    exact hm
  let R (p : List ℕ × Finset ℕ) (B : Set ℕ) :=
    Rich J f p.1 p.2 → (p.2 : Set ℕ) ⊆ B →
      ∃ m : ℕ, ∃ c : Finset ℕ, (c : Set ℕ) ⊆ B ∧ Rich J f (m :: p.1) c
  have all (p : List ℕ × Finset ℕ) : Demand J (R p) := by
    by_cases h : Rich J f p.1 p.2
    · exact Demand.mono (h.next hj.1) (fun _ h' _ => h')
    · exact demand_true hj.1 fun _ h' => False.elim (h h')
  obtain ⟨B,hB,steps⟩ := (demand_all all).realize hs
  let S := {p : List ℕ × Finset ℕ // Rich J f p.1 p.2 ∧ (p.2 : Set ℕ) ⊆ B}
  have jump (p : S) : ∃ m : ℕ, ∃ q : S, q.val.1 = m :: p.val.1 := by
    obtain ⟨m,c,hc,h'⟩ := steps p.val p.property.1 p.property.2
    exact ⟨m,⟨(m :: p.val.1,c),h',hc⟩,rfl⟩
  choose d step eq using jump
  let q (n : ℕ) := Nat.rec (motive := fun _ => S)
    ⟨([],∅),start hj hp hr,by simp⟩ (fun _ p => step p) n
  let z (n : ℕ) := d (q n)
  have he (n : ℕ) : (q n).val.1 = past z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (step (q n)).val.1 = _
      rw [eq,ih]
      rfl
  have pos : f z ∈ (codes J)ᶜ := hr ▸ (mem_range_self z : f z ∈ range f)
  apply pos
  refine J.subset_small hB ?_
  intro i hi
  change f z i = true at hi
  choose y hy hd using fun n => bit (q n).property.1 hj i
  have cv : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    have ht := hy n
    rw [he,past_length] at ht
    exact (digit ht j hn).symm
  have hv := (((continuous_apply i).comp hf).tendsto z).comp cv
  obtain ⟨n,hn⟩ := (hv.eventually
    ((isOpen_discrete ({true} : Set Bool)).eventually_mem hi)).exists
  exact (q n).property.2 (hd n hn)

/-- Filter form of the Miller dichotomy for a coanalytic ideal. -/
theorem ss_iff_finiteSquare (hj : Admissible J) (ha : AnalyticSet (codes J)ᶜ) :
    ShelahSteprans J ↔ Katetov finiteSquare J := by
  refine ⟨fun hs => ?_,fun h => ss_of_not_weakP hj.1 (fun hw => hw.not_finiteSquare h)⟩
  by_contra hn
  exact not_ss_of_weakP hj ((weakP_iff_not_finiteSquare hj.1).mpr hn) ha hs

/-- BGHR, Theorem 14, on *every* Borel ideal containing finite sets. -/
theorem borel_ss_iff (hj : Admissible J) (hb : MeasurableSet (codes J)) :
    ShelahSteprans J ↔ Katetov finiteSquare J := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) :=
    completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact ss_iff_finiteSquare hj hb.compl.analyticSet

theorem determined_of_analytic (hj : Admissible J) (ha : AnalyticSet (codes J)ᶜ) :
    Determined J :=
  (determined_iff hj).mpr (ss_iff_finiteSquare hj ha)

end SetIdeal.Laflamme

namespace MADTheory
open SetIdeal.Laflamme

/-- An SS AD family has a non-coanalytic generated ideal. This concerns
the ideal, not the point set of family members. -/
theorem noncoanalytic_of_ss {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A) :
    ¬ AnalyticSet (SetIdeal.codes (generatedIdeal A))ᶜ :=
  fun had => (game_undetermined_iff_ss ha).mpr h
    (determined_of_analytic (generated_admissible ha) had)

end MADTheory
end InfinitaryCombinatorics
