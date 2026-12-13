import InfinitaryCombinatorics.Forcing.Names
import Mathlib.Order.Disjointed

/-! Eventual domination of two arbitrary Baire names. Finite refinement
suffices for diagonalization, even without countable distributivity. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B]

noncomputable def relationValue (R : ℕ → ℕ → Prop) (v w : ℕ → B) : B :=
  ⨅ a, ⨅ b, ⨅ _ : ¬ R a b, (v a ⊓ w b)ᶜ

theorem relationValue.decide {R : ℕ → ℕ → Prop} {v w : ℕ → B} {a b : ℕ}
    {p : B} (pos : p ≠ ⊥) (l : p ≤ v a) (r : p ≤ w b) (h : p ≤ relationValue R v w) :
    R a b := by
  by_contra n
  have e : p ≤ (v a ⊓ w b)ᶜ := h.trans ((iInf_le _ a).trans ((iInf_le _ b).trans (iInf_le _ n)))
  exact pos (bot_unique ((le_inf (le_inf l r) e).trans inf_compl_eq_bot.le))

noncomputable def leStar (v w : ℕ → ℕ → B) : B :=
  ⨆ k : ℕ, ⨅ n ≥ k, relationValue (· ≤ ·) (v n) (w n)

theorem leStar_self {v : ℕ → ℕ → B} (hv : PartitionName v) : leStar v v = ⊤ := by
  refine top_unique (le_iSup_of_le 0 (le_iInf fun n => le_iInf fun _ =>
    le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_))
  exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr
    (inf_le_right.trans (hv.2 n a b (fun e => h e.le)).le))

private theorem finite_bound (f : ℕ → ℕ → ℕ → B) (hf : ∀ i, PartitionName (f i))
    (n k : ℕ) {p : B} (hp : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ b : ℕ, ∀ i < k, ∀ a > b, q ≤ (f i n a)ᶜ := by
  induction k generalizing p with
  | zero => exact ⟨p,le_rfl,hp,0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := (hf k).possible hp n
    obtain ⟨q,l,nz,b,h⟩ := ih hm
    refine ⟨q,l.trans inf_le_left,nz,max m b,fun i hi a ha => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e | lt
    · subst i
      exact (l.trans inf_le_right).trans (le_compl_iff_disjoint_right.mpr
        (disjoint_iff.mpr ((hf k).2 n m a ((le_max_left _ _).trans_lt ha).ne)))
    exact h _ lt _ ((le_max_right _ _).trans_lt ha)

theorem diagonal (f : ℕ → ℕ → ℕ → B) (hf : ∀ i, PartitionName (f i)) :
    ∃ g, PartitionName g ∧ ∀ i, leStar (f i) g = ⊤ := by
  let cap (n b : ℕ) := ⨅ i < n, ⨅ a > b, (f i n a)ᶜ
  have total (n) : (⨆ b, cap n b) = ⊤ := by
    by_contra e
    have nz : (⨆ b, cap n b)ᶜ ≠ ⊥ := by simpa using e
    obtain ⟨q,l,pos,b,h⟩ := finite_bound f hf n n nz
    have u : q ≤ cap n b := le_iInf fun i => le_iInf fun hi =>
      le_iInf fun a => le_iInf fun ha => h i hi a ha
    exact pos (bot_unique ((le_inf (u.trans (le_iSup _ b)) l).trans inf_compl_eq_bot.le))
  let g n := disjointed (cap n)
  refine ⟨g,⟨fun n => (iSup_disjointed _).trans (total n),
    fun n _ _ ne => (disjoint_disjointed (cap n) ne).eq_bot⟩,fun i => ?_⟩
  refine top_unique (le_iSup_of_le (i+1) (le_iInf fun n => le_iInf fun hi =>
    le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_))
  have l : g n b ≤ (f i n a)ᶜ := (disjointed_le (cap n) b).trans
    ((iInf_le _ i).trans ((iInf_le _ hi).trans ((iInf_le _ a).trans (iInf_le _ (lt_of_not_ge h)))))
  exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr
    (inf_le_right.trans ((le_compl_iff_disjoint_left.mp l).eq_bot.le)))

theorem small_bounded {J : Type} (small : #J < ℵ₁) (f : J → ℕ → ℕ → B)
    (hf : ∀ j, PartitionName (f j)) :
    ∃ g, PartitionName g ∧ ∀ j, leStar (f j) g = ⊤ := by
  classical
  haveI : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
  rcases isEmpty_or_nonempty J with h | h
  · let g := fun (_ n : ℕ) => if n = 0 then (⊤ : B) else ⊥
    refine ⟨g,⟨fun _ => top_unique (le_iSup_of_le 0 (by simp [g])),?_⟩,isEmptyElim⟩
    intro i a b ne
    by_cases ha : a = 0
    · simp [g,ha,show b ≠ 0 from fun e => ne (ha.trans e.symm)]
    · simp [g,ha]
  obtain ⟨e,he⟩ := exists_surjective_nat J
  obtain ⟨g,hg,b⟩ := diagonal (fun i => f (e i)) (fun i => hf _)
  refine ⟨g,hg,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := he j
  exact b i

/-- Witnesses and lower bounds both quantify over full names. The two
relations in an exact calculation need not have the same domains. -/
def BoundingValue {X Y : Type} (D : X → Prop) (E : Y → Prop)
    (v : X → Y → B) (κ : Cardinal) : Prop :=
  (∃ F : Set X, #F ≤ κ ∧ (∀ x ∈ F, D x) ∧ ∀ y, E y → (⨅ x ∈ F, v x y) = ⊥) ∧
  ∀ (J : Type), #J < κ → ∀ f : J → X, (∀ j, D (f j)) →
    ∃ y, E y ∧ ∀ j, v (f j) y = ⊤

def DominatingValue {X Y : Type} (D : X → Prop) (E : Y → Prop)
    (v : X → Y → B) (κ : Cardinal) : Prop :=
  (∃ F : Set Y, #F ≤ κ ∧ (∀ y ∈ F, E y) ∧ ∀ x, D x → (⨆ y ∈ F, v x y) = ⊤) ∧
  ∀ (J : Type), #J < κ → ∀ f : J → Y, (∀ j, E (f j)) →
    ∃ x, D x ∧ ∀ j, v x (f j) = ⊥


end InfinitaryCombinatorics.Forcing
