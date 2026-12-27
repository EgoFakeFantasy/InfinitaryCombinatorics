import InfinitaryCombinatorics.MAD.SacksNewReal
import InfinitaryCombinatorics.MAD.Tight
import InfinitaryCombinatorics.Forcing.IdealNames
import Mathlib.Logic.Encodable.Basic

/-!
# Binary forks and destruction by a fresh real

From the Meeting MAD series, MeetingMADBoundary/FiniteFork.lean and
Destruction.lean at 78727b12a30679e28900f92eaafa0d370d2252d2.

An AD family may have fewer than 𝔟 exceptional members. For the rest,
incompatible labels must give finite intersections. The resulting
injection has at most one visiting branch per member. The last lemma
uses this property alone below an arbitrary Boolean condition.
-/
namespace InfinitaryCombinatorics.MADTheory.SacksFork
open Set Cardinal Invariants SetIdeal Forcing

/-- An immutable initial-segment label. Bits at and above the stopping
coordinate are ignored. -/
structure Label (α : Type*) where
  stop : α
  bit : α → Bool

namespace Label
variable {α : Type*} [LinearOrder α]

def Prefix (l r : Label α) : Prop :=
  l.stop ≤ r.stop ∧ ∀ i < l.stop, l.bit i = r.bit i

def Compatible (l r : Label α) : Prop := Prefix l r ∨ Prefix r l

theorem Prefix.refl (l : Label α) : Prefix l l := ⟨le_rfl, fun _ _ => rfl⟩

theorem Prefix.trans {l m r : Label α} (h : Prefix l m) (k : Prefix m r) :
    Prefix l r := ⟨h.1.trans k.1, fun i hi => (h.2 i hi).trans (k.2 i (hi.trans_le h.1))⟩

theorem compatible_of_common {l m r : Label α} (h : Prefix l r) (k : Prefix m r) :
    Compatible l m := by
  rcases le_total l.stop m.stop with le | le
  · exact Or.inl ⟨le, fun i hi => (h.2 _ hi).trans (k.2 _ (hi.trans_le le)).symm⟩
  · exact Or.inr ⟨le, fun i hi => (k.2 _ hi).trans (h.2 _ (hi.trans_le le)).symm⟩

end Label

/-- A binary tree of positive sets with incompatible sibling labels.
The list order agrees with the reversed prefixes of `PiNat.res`. -/
structure ForkTree {α : Type*} [LinearOrder α] (E : Set (Set ℕ)) where
  held : List Bool → Set ℕ
  history : List Bool → Label α
  terminal : E → Label α
  positive : ∀ s, ¬ InIdeal E (held s)
  child_subset : ∀ b s, held (b :: s) ⊆ held s
  child_prefix : ∀ b s, Label.Prefix (history s) (history (b :: s))
  child_incompatible : ∀ s, ¬ Label.Compatible (history (false :: s)) (history (true :: s))
  terminal_not_prefix : ∀ e s, ¬ Label.Prefix (terminal e) (history s)

namespace ForkTree
variable {α : Type*} [LinearOrder α] {E : Set (Set ℕ)} (T : ForkTree (α := α) E)

theorem branch_held_subset (x : Sacks.Space) {m n : ℕ} (h : m ≤ n) :
    T.held (PiNat.res x n) ⊆ T.held (PiNat.res x m) := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hn ih =>
    rw [PiNat.res_succ]
    exact (T.child_subset _ _).trans ih

theorem compatible_branch_subsingleton (e : E) :
    {x : Sacks.Space | ∀ n, Label.Compatible (T.history (PiNat.res x n)) (T.terminal e)}.Subsingleton := by
  intro x hx y hy
  funext i
  have he : ∀ n, PiNat.res x n = PiNat.res y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hX := hx (n+1)
      have hY := hy (n+1)
      rw [PiNat.res_succ] at hX hY ⊢
      have Hx : Label.Prefix (T.history (x n :: PiNat.res x n)) (T.terminal e) :=
        hX.resolve_right (T.terminal_not_prefix e _)
      have Hy : Label.Prefix (T.history (y n :: PiNat.res y n)) (T.terminal e) :=
        hY.resolve_right (T.terminal_not_prefix e _)
      rw [ih] at Hx ⊢
      have hb : x n = y n := by
        cases hxn : x n <;> cases hyn : y n <;> try rfl
        · exact (T.child_incompatible _ (Label.compatible_of_common
            (hxn ▸ Hx) (hyn ▸ Hy))).elim
        · exact (T.child_incompatible _ (Label.compatible_of_common
            (hyn ▸ Hy) (hxn ▸ Hx))).elim
      rw [hb,PiNat.res_succ]
  exact PiNat.res_eq_res.mp (he (i+1)) (Nat.lt_succ_self _)

end ForkTree

/-- Choose distinct physical points from a countable list of infinite
domains by a strictly increasing numerical recursion. -/
theorem injective_points (Y : List Bool → Set ℕ) (hi : ∀ s, (Y s).Infinite) :
    ∃ p : List Bool → ℕ, Function.Injective p ∧ ∀ s, p s ∈ Y s := by
  classical
  let dec (n : ℕ) : List Bool := (Encodable.decode n).getD []
  have hdec (s : List Bool) : dec (Encodable.encode s) = s := by simp [dec]
  have next (n l : ℕ) : ∃ k ∈ Y (dec n), l < k := by
    obtain ⟨k,hk,hge⟩ := infinite_tail_point (hi (dec n)) (l+1)
    exact ⟨k,hk,by omega⟩
  choose q hq hge using next
  let a : ℕ → ℕ := Nat.rec (q 0 0) (fun n v => q (n+1) v)
  have ha (n : ℕ) : a n ∈ Y (dec n) := by cases n <;> exact hq _ _
  have hs : StrictMono a := strictMono_nat_of_lt_succ (fun n => hge _ _)
  refine ⟨fun s => a (Encodable.encode s), hs.injective.comp Encodable.encode_injective,?_⟩
  intro s
  simpa only [hdec] using ha (Encodable.encode s)

/-- A single set orthogonal to all members of B meets every node infinitely. -/
theorem clear_support {E B : Set (Set ℕ)} (ha : ADFamily E) (hBE : B ⊆ E)
    (hb : #B < boundingNumber) (Y : List Bool → Set ℕ)
    (hp : ∀ s, ¬ InIdeal E (Y s)) :
    ∃ Z, Z ∈ Orthogonal B ∧ ∀ s, (Y s ∩ Z).Infinite := by
  classical
  let dec (n : ℕ) : List Bool := (Encodable.decode n).getD []
  have hdec (s : List Bool) : dec (Encodable.encode s) = s := by simp [dec]
  obtain ⟨Z,_,ho,hi⟩ := simultaneous_escape (ha.mono hBE) hb
    (fun n => Y (dec n)) (fun n h => hp _ (ideal_grow hBE h))
  exact ⟨Z,ho,fun s => by simpa only [hdec] using hi (Encodable.encode s)⟩

theorem branch_map_inj {p : List Bool → ℕ} (hp : Function.Injective p)
    (x : Sacks.Space) : Function.Injective (fun n => p (PiNat.res x n)) := by
  intro n m h
  simpa only [PiNat.res_length] using congrArg List.length (hp h)

theorem no_visits_of_finite_hits {p : List Bool → ℕ} {e : Set ℕ} {x : Sacks.Space}
    (h : {n : ℕ | p (PiNat.res x n) ∈ e}.Finite) :
    x ∉ Sacks.visits (p ⁻¹' e) := by
  intro hv
  obtain ⟨N,hN⟩ := h.bddAbove
  obtain ⟨n,hn,hn'⟩ := hv (N+1)
  exact (by omega : ¬ n ≤ N) (hN hn')

/-- Choose distinct points so each member of E has at most one branch
visiting it infinitely often. Maximality of E is unnecessary. -/
theorem fork_tree_unique_visits {α : Type*} [LinearOrder α]
    {E B : Set (Set ℕ)} (ha : ADFamily E)
    (T : ForkTree (α := α) E) (hBE : B ⊆ E) (hb : #B < boundingNumber)
    (haway : ∀ (e : E), e.val ∉ B → ∀ s,
      ¬ Label.Compatible (T.history s) (T.terminal e) → (T.held s ∩ e.val).Finite) :
    ∃ p : List Bool → ℕ, Function.Injective p ∧
      (∀ s, p s ∈ T.held s) ∧
      (∀ e ∈ E, (Sacks.visits (p ⁻¹' e)).Subsingleton) := by
  obtain ⟨Z,hZ,hi⟩ := clear_support ha hBE hb T.held T.positive
  obtain ⟨p,hp,hm⟩ := injective_points (fun s => T.held s ∩ Z) hi
  refine ⟨p,hp,fun s => (hm s).1,?_⟩
  intro e he
  by_cases heB : e ∈ B
  · intro x hx y hy
    have hf : {n : ℕ | p (PiNat.res x n) ∈ e}.Finite :=
      ((hZ e heB).preimage (branch_map_inj hp x).injOn).subset
        (fun n hn => ⟨(hm _).2,hn⟩)
    exact (no_visits_of_finite_hits hf hx).elim
  · have compat (x : Sacks.Space) (hx : x ∈ Sacks.visits (p ⁻¹' e)) :
        ∀ n, Label.Compatible (T.history (PiNat.res x n)) (T.terminal ⟨e,he⟩) := by
      intro n
      by_contra hcomp
      have hf := haway ⟨e,he⟩ heB (PiNat.res x n) hcomp
      have hfin : {m : ℕ | p (PiNat.res x m) ∈ e}.Finite := by
        apply ((finite_lt_nat n).union (hf.preimage (branch_map_inj hp x).injOn)).subset
        intro m hm'
        by_cases hlt : m < n
        · exact Or.inl hlt
        · exact Or.inr ⟨(T.branch_held_subset x (Nat.le_of_not_gt hlt)) (hm _).1,hm'⟩
      exact no_visits_of_finite_hits hfin hx
    intro x hx y hy
    exact T.compatible_branch_subsingleton ⟨e,he⟩ (compat x hx) (compat y hy)

/-- A fresh binary real yields an infinite name orthogonal to the entire
generated ideal whenever the coding injection has unique visits. -/
theorem unique_visits_destroys {E : Set (Set ℕ)}
    {p : List Bool → ℕ} (hp : Function.Injective p)
    (h : ∀ e ∈ E, (Sacks.visits (p ⁻¹' e)).Subsingleton)
    {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → Bool → B} {q : B}
    (hv : PartitionName v) (fresh : Sacks.Fresh v q) :
    Sacks.Destroys (generatedIdeal E) q := by
  have hinf : q ≤ infiniteValue (Sacks.reports v p) :=
    Sacks.reports_infinite hv fresh (fun m => by
      apply Sacks.trace_small.mpr
      apply Set.countable_empty.mono
      intro x hx
      have hf : {n : ℕ | p (PiNat.res x n) ∈ Iio m}.Finite :=
        (finite_Iio m).preimage (branch_map_inj hp x).injOn
      exact (no_visits_of_finite_hits hf hx).elim)
  have hfin : ∀ e ∈ E, q ≤ finiteOn (Sacks.reports v p) e := fun e he =>
    Sacks.reports_finite hv fresh (Sacks.trace_small.mpr (h e he).countable)
  exact ⟨Sacks.reports v p,hinf,fun a ha => finiteOn_ideal ha hfin⟩

end InfinitaryCombinatorics.MADTheory.SacksFork
