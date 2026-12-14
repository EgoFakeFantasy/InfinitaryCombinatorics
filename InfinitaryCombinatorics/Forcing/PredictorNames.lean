import InfinitaryCombinatorics.Invariants.Prediction
import InfinitaryCombinatorics.Forcing.GroundValues
import InfinitaryCombinatorics.Forcing.Projection

/-! Both the infinite domain and the table of a predictor can be new.
The arguments of the table are ground finite sequences. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

abbrev PredictorCode (B : Type) := (ℕ → B) × (∀ n : ℕ, (Fin n → ℕ) → ℕ → B)

variable {B : Type} [CompleteBooleanAlgebra B]

def PredictorName (p : PredictorCode B) : Prop :=
  InfiniteName p.1 ∧ ∀ n, PartitionName (p.2 n)

noncomputable def prefixValue (x : ℕ → ℕ → B) {n : ℕ} (s : Fin n → ℕ) : B :=
  ⨅ i : Fin n, x i (s i)

noncomputable def predictsValue (x : ℕ → ℕ → B) (p : PredictorCode B) : B :=
  ⨆ k, ⨅ n ≥ k, ⨅ s : Fin n → ℕ, ⨅ a,
    (p.1 n ⊓ prefixValue x s ⊓ x n a ⊓ (p.2 n s a)ᶜ)ᶜ

theorem predicts_bound {x : ℕ → ℕ → B} {p : PredictorCode B} {q : B} {k : ℕ}
    (h : ∀ n ≥ k, ∀ (s : Fin n → ℕ) a, q ⊓ (p.1 n ⊓ prefixValue x s ⊓ x n a) ≤
      p.2 n s a) : q ≤ predictsValue x p := by
  refine le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun s =>
    le_iInf fun a => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_))
  rw [← inf_assoc]
  exact bot_unique ((inf_le_inf_right _ (h n hn s a)).trans inf_compl_eq_bot.le)

noncomputable def checkPredictor (B : Type) [CompleteBooleanAlgebra B] (p : Predictor) :
    PredictorCode B := (checkSubset B p.1.val,fun n => checkName B (p.2 n))

theorem check_predictor [Nontrivial B] (p : Predictor) : PredictorName (checkPredictor B p) :=
  ⟨infinite_check.mpr p.1.property,fun _ => check_partition _⟩

theorem predicts_check [Nontrivial B] (x : ℕ → ℕ) (p : Predictor) :
    predictsValue (checkName B x) (checkPredictor B p) = ⊤ ↔ Predicts x p := by
  classical
  constructor
  · intro h
    unfold predictsValue at h
    obtain ⟨k,pos⟩ := positive_join (ne_of_eq_of_ne h top_ne_bot)
    refine ⟨k,fun n hn mem => ?_⟩
    let s : Fin n → ℕ := fun i => x i
    change p.2 n s = x n
    by_contra ne
    apply pos
    refine bot_unique ((iInf_le _ n).trans ((iInf_le _ hn).trans
      ((iInf_le _ s).trans ((iInf_le _ (x n)).trans ?_))))
    change p.2 n (fun i => x i) ≠ x n at ne
    simp [checkPredictor,checkSubset,mem,prefixValue,checkName,ne,s]
  rintro ⟨k,hk⟩
  refine top_unique (predicts_bound (k := k) fun n hn s a => ?_)
  by_cases mem : n ∈ p.1.val
  · by_cases eq : (fun i : Fin n => x i) = s
    · subst s
      by_cases e : x n = a
      · simp [checkPredictor,checkName,hk n hn mem,e]
      simp [checkName,e]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    have z : prefixValue (checkName B x) s = ⊥ :=
      bot_unique ((iInf_le _ i).trans (by simp [checkName,show x i ≠ s i from hi]))
    simp [z]
  simp [checkPredictor,checkSubset,mem]

theorem PredictorName.of_real {x : ℕ → ℕ → B} (hx : PartitionName x) :
    ∃ p : PredictorCode B, PredictorName p ∧ predictsValue x p = ⊤ := by
  let p : PredictorCode B := (fun _ => ⊤,fun n _ => x n)
  have infi : InfiniteName p.1 :=
    fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))
  refine ⟨p,⟨infi,fun n => ⟨fun _ => hx.1 n,fun _ => hx.2 n⟩⟩,?_⟩
  exact top_unique (predicts_bound (k := 0) fun _ _ _ _ => inf_le_right.trans inf_le_right)


end InfinitaryCombinatorics.Forcing
