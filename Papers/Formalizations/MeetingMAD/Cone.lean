import Formalizations.MeetingMAD.Core

namespace Formalizations.MeetingMAD

open Set
universe u v
variable {α : Type u} {P : Type v} [Preorder P]

/-- The precise countable-chain upper-bound condition used by the direct
collapse proof. It does not require incompatible states to have an upper. -/
def ChainUpper (P : Type v) [Preorder P] : Prop :=
  ∀ a : ℕ → P, Monotone a → ∃ u, ∀ i, a i ≤ u

/-- A monotone small-valued map has a uniformly bounded stronger cone. -/
theorem cone_uniform_bound {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (φ : P → Bank α) (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (p : P) (hs : ∀ q, p ≤ q → Small r (φ q)) :
    ∃ q, p ≤ q ∧ ∃ K, ∀ u, q ≤ u → TailBound r (φ u) K := by
  classical
  by_contra! h
  have hstep : ∀ (q : {q : P // p ≤ q}) (m : ℕ),
      ∃ u : {q : P // p ≤ q}, q.val ≤ u.val ∧ ¬TailBound r (φ u.val) m := by
    intro q m
    obtain ⟨u,hqu,hu⟩ := h q.val q.property m
    exact ⟨⟨u,le_trans q.property hqu⟩,hqu,hu⟩
  choose next hnext hbad using hstep
  let a : ℕ → {q : P // p ≤ q} := Nat.rec ⟨p,le_rfl⟩ (fun m q => next q m)
  have ha : Monotone (fun m => (a m).val) :=
    monotone_nat_of_le_succ (fun m => hnext (a m) m)
  obtain ⟨U,hU⟩ := hc _ ha
  have hpU : p ≤ U := hU 0
  obtain ⟨K,N,hN⟩ := hs U hpU
  obtain ⟨M,hM⟩ := hm _ _ (hU (K+1))
  apply hbad (a K) K
  refine ⟨max N M, fun n hn => ?_⟩
  exact le_trans (hr n (hM n (by omega))) (hN n (by omega))

/-- Failure of simultaneous escape on every stronger cone is precisely
the positive hitting condition used in the inductive proof. -/
def DenseHit (D : Bank α) (r : ℕ → Set α → ℕ) (φ : P → Bank α) : Prop :=
  ∀ p R, Admissible D R → Positive r R →
    ∃ q, p ≤ q ∧ ¬TailDisjoint R (φ q)

structure ConeStage (D : Bank α) (r : ℕ → Set α → ℕ)
    (φ : P → Bank α) where
  p : P
  op : ℕ → Set α → Set α
  mono : ∀ n, Monotone (op n)
  k : ℕ
  bound : ∀ q, p ≤ q → TailBound r (fun n => op n (φ q n)) k

namespace ConeStage
variable {D : Bank α} {r : ℕ → Set α → ℕ} {φ : P → Bank α}

noncomputable def nextWithLE (h : ConeStage D r φ)
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit D r φ) : {g : ConeStage D r φ // h.p ≤ g.p} := by
  classical
  let op : ℕ → Set α → Set α := fun n A => {x ∈ D n | h.k < r n (h.op n (insert x A))}
  have hop : ∀ n, Monotone (op n) := fun n A B hab x hx =>
    ⟨hx.1,lt_of_lt_of_le hx.2 (hr n (h.mono n (insert_subset_insert hab)))⟩
  let ψ : P → Bank α := fun q n => op n (φ q n)
  have hψmono : ∀ a b, a ≤ b → TailSubset (ψ a) (ψ b) := by
    intro a b hab
    obtain ⟨N,hN⟩ := hm a b hab
    exact ⟨N,fun n hn => hop n (hN n hn)⟩
  have hψsmall : ∀ q, h.p ≤ q → Small r (ψ q) := by
    intro q hq
    by_contra hnot
    obtain ⟨u,hqu,hbad⟩ :=
      hhit q (ψ q) (fun n x hx => hx.1) ((positive_iff_not_small _ _).2 hnot)
    obtain ⟨N,hN⟩ := hm q u hqu
    obtain ⟨M,hM⟩ := h.bound u (le_trans hq hqu)
    apply hbad
    refine ⟨max N M,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro x hx hxu
    have hincl : insert x (φ q n) ⊆ φ u n :=
      insert_subset hxu (hN n (by omega))
    exact not_lt_of_ge (le_trans (hr n (h.mono n hincl)) (hM n (by omega))) hx.2
  let hnew := cone_uniform_bound hr hc ψ hψmono h.p hψsmall
  let q := Classical.choose hnew
  have hq := Classical.choose_spec hnew
  let k := Classical.choose hq.2
  exact ⟨⟨q,op,hop,k,Classical.choose_spec hq.2⟩,hq.1⟩

noncomputable def next (h : ConeStage D r φ)
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit D r φ) : ConeStage D r φ :=
  (h.nextWithLE hr hc hm hhit).val
theorem le_next (h : ConeStage D r φ)
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit D r φ) : h.p ≤ (h.next hr hc hm hhit).p := (h.nextWithLE hr hc hm hhit).property

theorem next_op (h : ConeStage D r φ)
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit D r φ) (n : ℕ) (A : Set α) :
    (h.next hr hc hm hhit).op n A =
      {x ∈ D n | h.k < r n (h.op n (insert x A))} := rfl

end ConeStage

/-- A pure empty-survival obstruction follows from a small-valued monotone
map on a countably closed preorder with no escape on any stronger cone. -/
theorem survives_of_denseHit {D : Bank α} {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P)
    (φ : P → Bank α) (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (p : P) (hs : ∀ q, p ≤ q → Small r (φ q))
    (hhit : DenseHit D r φ) : ∃ c, EmptySurvives D r c := by
  classical
  obtain ⟨q,hpq,K,hK⟩ := cone_uniform_bound hr hc φ hm p hs
  let init : ConeStage D r φ := ⟨q,fun _ A => A,fun _ => monotone_id,K,hK⟩
  let stages : ℕ → ConeStage D r φ :=
    Nat.rec init (fun _ h => h.next hr hc hm hhit)
  let c : ℕ → ℕ := fun j => (stages j).k
  have hmono : Monotone (fun j => (stages j).p) :=
    monotone_nat_of_le_succ (fun m => (stages m).le_next hr hc hm hhit)
  obtain ⟨U,hU⟩ := hc _ hmono
  have heq : ∀ j n A, (stages j).op n A = derivative (D n) (r n) c j A := by
    intro j
    induction j with
    | zero => intro n A; rfl
    | succ j ih =>
      intro n A
      change ((stages j).next hr hc hm hhit).op n A = _
      rw [ConeStage.next_op,derivative]
      simp only [ih, c]
  refine ⟨c,fun j => ?_⟩
  obtain ⟨N,hN⟩ := (stages j).bound U (hU j)
  refine ⟨N,fun n hn => ?_⟩
  change r n (derivative (D n) (r n) c j ∅) ≤ c j
  rw [← heq]
  exact le_trans (hr n ((stages j).mono n (empty_subset _))) (hN n hn)

end Formalizations.MeetingMAD