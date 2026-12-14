import InfinitaryCombinatorics.Forcing.RandomFubini
import InfinitaryCombinatorics.Forcing.RandomCollision
import InfinitaryCombinatorics.Forcing.PredictorNames

/-! Read a predictor as a single sequence of bits, with one bit for
each active position and one bit for each table assertion. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon Filter
open scoped ENNReal

variable {I : Type}

abbrev Query := ℕ ⊕ (Σ n : ℕ, (Fin n → ℕ) × ℕ)

def Coherent (e : Query → ℕ) (y : Bits) : Prop :=
  {n | y (e (.inl n)) = true}.Infinite ∧
    ∀ (n : ℕ) (s : Fin n → ℕ) a b, y (e (.inr ⟨n,s,a⟩)) = true →
      y (e (.inr ⟨n,s,b⟩)) = true → a = b

/-- Existence of a digit is unnecessary for this estimate. In a null
section argument an undefined table entry may be filled arbitrarily. -/
theorem read_predictor {p : PredictorCode (Algebra I)} (hp : PredictorName p) :
    ∃ (e : Query → ℕ) (f : Sample I → Bits), Measurable f ∧
      (∀ n, value (prob I) {x | f x (e (.inl n)) = true} = p.1 n) ∧
      (∀ n s a, value (prob I) {x | f x (e (.inr ⟨n,s,a⟩)) = true} = p.2 n s a) ∧
      (∀ᵐ x ∂prob I, Coherent e (f x)) ∧
      ∃ S : Set I, S.Countable ∧ ∀ i ∉ S, IndepFun f (fun x => x i) (prob I) := by
  classical
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat Query
  let v : Query → Algebra I := Sum.elim p.1 (fun t => p.2 t.1 t.2.1 t.2.2)
  obtain ⟨f,m,h,supp⟩ := read (v ∘ Function.invFun e)
  have eq (t : Query) : value (prob I) {x | f x (e t) = true} = v t :=
    (h (e t)).trans (congrArg v (Function.leftInverse_invFun inj t))
  refine ⟨e,f,m,fun n => eq (.inl n),fun n s a => eq (.inr ⟨n,s,a⟩),?_,supp⟩
  have active : Measurable (fun x n => f x (e (.inl n))) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp m
  have inf := reading_infinite hp.1 active (fun n => eq (.inl n))
  have meas (t : Query) : MeasurableSet {x | f x (e t) = true} :=
    ((measurable_pi_apply _).comp m) (measurableSet_singleton true)
  have unique (n : ℕ) (s : Fin n → ℕ) (a b : ℕ) :
      ∀ᵐ x ∂prob I, f x (e (.inr ⟨n,s,a⟩)) = true →
        f x (e (.inr ⟨n,s,b⟩)) = true → a = b := by
    by_cases ne : a = b
    · exact Eventually.of_forall fun _ _ _ => ne
    let t : Query := .inr ⟨n,s,a⟩
    let u : Query := .inr ⟨n,s,b⟩
    have z := (value_bot (μ := prob I) ((meas t).inter (meas u))).mp
      ((value_inter (meas t) (meas u)).trans
        ((congrArg₂ (· ⊓ ·) (eq t) (eq u)).trans ((hp.2 n).2 s a b ne)))
    have absent : ∀ᵐ x ∂prob I, ¬ (f x (e t) = true ∧ f x (e u) = true) := by
      rw [ae_iff]
      simp only [not_not]
      exact z
    filter_upwards [absent] with x hx
    exact fun ha hb => False.elim (hx ⟨ha,hb⟩)
  have all := ae_all_iff.mpr fun n => ae_all_iff.mpr fun s =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr (unique n s a)
  filter_upwards [inf,all] with x hx ux
  exact ⟨hx,ux⟩

end Random.Product


end InfinitaryCombinatorics.Forcing
