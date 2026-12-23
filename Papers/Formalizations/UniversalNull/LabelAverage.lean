import Formalizations.UniversalNull.StoneMixture
import Formalizations.UniversalNull.RandomState

/-! A finite iterated integral on point assignments, positive on every
nonempty product of clopens. No Fubini theorem for charges is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set SamplerState Filter
open scoped ENNReal

variable {T ι : Type*} [CompleteBooleanAlgebra T] [Fintype ι]

abbrev Average (X : Type*) := (X → ℝ≥0∞) →+ ℝ≥0∞

theorem average_constant {X : Type*} (J : Average X) (one : ∀ r, J (fun _ => r) = r)
    {f : X → ℝ≥0∞} {r : ℝ≥0∞} (h : ∀ x, f x = r) : J f = r :=
  (congrArg J (funext h)).trans (one r)

theorem average_charge {X A : Type*} [BooleanAlgebra A]
    (J : Average X) (one : ∀ r, J (fun _ => r) = r)
    (p : X → A → ℝ≥0∞) (hp : ∀ x, Charge (p x)) :
    Charge (fun a => J (fun x => p x a)) := by
  refine ⟨average_constant J one (fun x => (hp x).1),
    average_constant J one (fun x => (hp x).2.1),fun a b h => ?_⟩
  simp_rw [fun x => (hp x).2.2 a b h]
  exact map_add J _ _

theorem label_average {p : T → ℝ≥0∞} (hp : Charge p)
    (pos : ∀ t, t ≠ ⊥ → 0 < p t) (ι : Type*) [Fintype ι] :
    ∃ J : Average (ι → Point T), (∀ r, J (fun _ => r) = r) ∧
      ∀ (t : ι → Label (Point T)), (∀ i, (t i).val.Nonempty) → ∀ r : ℝ≥0∞, 0 < r →
        ∃ d : ℝ≥0∞, 0 < d ∧ ∀ f : (ι → Point T) → ℝ≥0∞,
          (∀ z, (∀ i, z i ∈ (t i).val) → r ≤ f z) → d ≤ J f := by
  classical
  obtain ⟨σ,unit,hom,read⟩ := hp.integral
  have ne : (⊤ : T) ≠ ⊥ := by
    intro e
    have a := hp.2.1
    rw [e,hp.1] at a
    exact zero_ne_one a
  obtain ⟨x0,_⟩ := point_of_pos ne
  have step (s : Finset ι) :
      ∃ J : Average (ι → Point T), (∀ r, J (fun _ => r) = r) ∧
        ∀ (t : ι → Label (Point T)), (∀ i, (t i).val.Nonempty) → ∀ r : ℝ≥0∞, 0 < r →
          ∃ d : ℝ≥0∞, 0 < d ∧ ∀ f : (ι → Point T) → ℝ≥0∞,
            (∀ z, (∀ i ∈ s, z i ∈ (t i).val) → r ≤ f z) → d ≤ J f := by
    induction s using Finset.induction_on with
    | empty =>
      let J : Average (ι → Point T) := {
        toFun := fun f => f (fun _ => x0)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      exact ⟨J,fun r => rfl,fun t _ r h => ⟨r,h,fun f l => l _ (by simp)⟩⟩
    | @insert i s no ih =>
      obtain ⟨J,one,ok⟩ := ih
      let K : Average (ι → Point T) := {
        toFun := fun f => J (fun z => σ (fun x => f (Function.update z i x)))
        map_zero' := by simp [unit,one]
        map_add' := by
          intro f g
          simp only [Pi.add_apply]
          change J (fun z => σ ((fun x => f (Function.update z i x)) +
            (fun x => g (Function.update z i x)))) = _
          simp only [map_add]
          exact map_add J _ _ }
      refine ⟨K,fun r => by change J (fun _ => σ (fun _ => r)) = r; rw [unit,one],
        fun t ht r hr => ?_⟩
      obtain ⟨a,e⟩ := label_onto (t i)
      have ha : a ≠ ⊥ := by
        intro h
        obtain ⟨x,hx⟩ := ht i
        rw [← e,h] at hx
        change x ⊥ at hx
        simp at hx
      let v := min r 1
      have vp : 0 < v := lt_min hr zero_lt_one
      obtain ⟨d,hd,lb⟩ := ok t ht (v * p a) (ENNReal.mul_pos_iff.mpr ⟨vp,pos a ha⟩)
      refine ⟨d,hd,fun f hf => lb (fun z => σ (fun x => f (Function.update z i x))) ?_⟩
      intro z hz
      rw [← read a,← hom v (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
      apply RandomState.mono
      intro x
      dsimp only
      by_cases h : x ∈ traceSet a
      · rw [indicator_of_mem h,mul_one]
        apply (min_le_left r 1).trans
        apply hf
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | m
        · rw [Function.update_self,← e]
          exact h
        have hji : j ≠ i := fun h => no (h ▸ m)
        rw [Function.update_of_ne hji]
        exact hz _ m
      rw [indicator_of_notMem h,mul_zero]
      exact zero_le
  obtain ⟨J,one,h⟩ := step Finset.univ
  exact ⟨J,one,fun t ht r hr => by simpa using h t ht r hr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
