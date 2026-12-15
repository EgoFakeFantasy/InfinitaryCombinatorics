import InfinitaryCombinatorics.MAD.WeakTightBorel

/-!
# Obstructions from analytic ideals

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families*, Definition 23, Lemma 24(2), and the remarks following it.
All ideals tested for extensions are proper and contain the singletons.
The hypothesis "not-P" concerns **every analytic P-ideal extension**;
it does not just say that the given ideal is not itself a P-ideal.

A pushforward of a P-ideal is again a P-ideal: retain only those values
whose entire fibre lies in the pseudo-union. This also gives a direct
proof with arbitrary Katětov maps, without representing analytic
P-ideals by submeasures.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MeasureTheory

variable {I J : SetIdeal ℕ}

theorem PIdeal.weakP (h : PIdeal I) (proper : I.IsProper) : WeakPIdeal I := by
  intro r small
  obtain ⟨a,ha,t⟩ := h (fun i => {y | r y = i}) small
  refine ⟨aᶜ,fun b => proper (I.subset_small (I.union_small ha b) ?_),?_⟩
  · intro y _
    exact em (y ∈ a)
  intro n
  exact (t n).subset fun _ u => ⟨u.2,u.1⟩

theorem PIdeal.image_map (h : PIdeal I) (f : ℕ → ℕ) : PIdeal (I.pushforward f) := by
  intro s hS
  obtain ⟨a,ha,e⟩ := h (fun n => f ⁻¹' s n) hS
  let t := {y | ∀ x, f x = y → x ∈ a}
  refine ⟨t,I.subset_small ha (fun x ht => ht x rfl),?_⟩
  intro n
  refine ((e n).image f).subset ?_
  rintro y ⟨u,b⟩
  obtain ⟨x,k⟩ := not_forall.mp (show ¬ ∀ x, f x = y → x ∈ a from b)
  obtain ⟨rfl,g⟩ := Classical.not_imp.mp k
  exact ⟨x,⟨u,g⟩,rfl⟩

theorem codes_image_map (h : AnalyticSet (codes I)) (f : ℕ → ℕ) :
    AnalyticSet (codes (I.pushforward f)) := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  letI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  letI : PolishSpace (ℕ → Bool) := by constructor
  exact h.preimage (f := fun (x : ℕ → Bool) n => x (f n)) (continuous_pi fun n => continuous_apply (f n))

def NoPEnvelope (J : SetIdeal ℕ) : Prop :=
  ∀ I : SetIdeal ℕ, Admissible I → AnalyticSet (codes I) → PIdeal I →
    ¬ ∀ s : Set ℕ, J.Small (· ∈ s) → I.Small (· ∈ s)

theorem noPEnvelope_iff_katetov (hj : Admissible J) :
    NoPEnvelope J ↔ ∀ I : SetIdeal ℕ, Admissible I → AnalyticSet (codes I) →
      PIdeal I → ¬ Katetov J I := by
  constructor
  · rintro h I hi a p ⟨f,l⟩
    exact h (I.pushforward f) ⟨hi.1.pushforward f,fun i => l _ (hj.2 i)⟩
      (codes_image_map a f) (p.image_map f) l
  intro h I hi a p l
  exact h I hi a p ⟨id,l⟩

/-- Lemma 24(2), with finite-to-one maps. -/
theorem noPEnvelope_iff_katetovBlass (hj : Admissible J) :
    NoPEnvelope J ↔ ∀ I : SetIdeal ℕ, Admissible I → AnalyticSet (codes I) →
      PIdeal I → ¬ KatetovBlass J I := by
  constructor
  · rintro h I hi a p ⟨f,_,l⟩
    exact (noPEnvelope_iff_katetov hj).mp h I hi a p ⟨f,l⟩
  intro h I hi a p l
  exact h I hi a p ⟨id,fun _ k => k,l⟩

theorem FiniteSquareLike.noPEnvelope (h : FiniteSquareLike J) : NoPEnvelope J :=
  fun I hi a p l => h I hi a (p.weakP hi.1).not_finiteSquare ⟨id,l⟩

theorem finiteSquareLike_iff_extensions (hj : Admissible J) :
    FiniteSquareLike J ↔ ∀ I : SetIdeal ℕ, Admissible I → AnalyticSet (codes I) →
      (∀ s : Set ℕ, J.Small (· ∈ s) → I.Small (· ∈ s)) → Katetov finiteSquare I := by
  constructor
  · intro h I hi a l
    by_contra k
    exact h I hi a k ⟨id,l⟩
  rintro h I hi a k ⟨f,l⟩
  exact k ((h (I.pushforward f) ⟨hi.1.pushforward f,fun i => l _ (hj.2 i)⟩
    (codes_image_map a f) l).trans ⟨f,fun _ e => e⟩)

theorem FiniteSquareLike.upward (h : FiniteSquareLike J) (k : Katetov J I) :
    FiniteSquareLike I := fun _ i a n g => h _ i a n (k.trans g)

theorem NoPEnvelope.upward (h : NoPEnvelope J) (hj : Admissible J)
    (k : Katetov J I) : NoPEnvelope I :=
  fun _ i a p l => (noPEnvelope_iff_katetov hj).mp h _ i a p (k.trans ⟨id,l⟩)

section Counting
open Cardinal TopologicalSpace
open scoped Classical

/-- There are at most continuum many analytic ideals, as opposed
to arbitrary ideals. No effective uniformization is used. -/
theorem analytic_ideal_card : #{I : SetIdeal ℕ | AnalyticSet (codes I)} ≤ 𝔠 := by
  let D := {I : SetIdeal ℕ | AnalyticSet (codes I)}
  have cover (J : D) : ∃ f : (ℕ → ℕ) → ℕ → Bool, Continuous f ∧ range f = codes J.val := by
    have a : AnalyticSet (codes J.val) := J.property
    rw [AnalyticSet] at a
    refine a.resolve_left ?_
    intro e
    have b : (fun _ : ℕ => false) ∈ codes J.val := by
      exact J.val.subset_small J.val.empty_small fun _ b => Bool.false_ne_true b
    rw [e] at b
    exact b
  choose f hf e using cover
  let g (J : D) (n : ℕ) : Set ℕ := {j | f J (denseSeq (ℕ → ℕ) n) j = true}
  have inj : Function.Injective g := by
    intro J K eq
    have c : f J = f K := by
      apply Continuous.ext_on (denseRange_denseSeq (ℕ → ℕ)) (hf J) (hf K)
      rintro _ ⟨n,rfl⟩
      funext j
      have h : (f J (denseSeq (ℕ → ℕ) n) j = true) ↔
          (f K (denseSeq (ℕ → ℕ) n) j = true) := by
        change j ∈ g J n ↔ j ∈ g K n
        rw [eq]
      simpa using h
    have d : codes J.val = codes K.val := by rw [← e,← e,c]
    apply Subtype.ext
    apply PcfProject.Ideal.ext
    intro s
    have h : (fun i => decide (s i)) ∈ codes J.val ↔
        (fun i => decide (s i)) ∈ codes K.val := by rw [d]
    simpa only [codes,mem_setOf,decide_eq_true_eq] using h
  refine (mk_le_of_injective inj).trans ?_
  simp only [mk_arrow,mk_set,mk_nat,lift_id,two_power_aleph0,continuum_power_aleph0,le_refl]

end Counting
end InfinitaryCombinatorics.SetIdeal
