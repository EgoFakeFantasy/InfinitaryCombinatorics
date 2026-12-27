import InfinitaryCombinatorics.Forcing.SacksFusion
import InfinitaryCombinatorics.Filters.Points
import InfinitaryCombinatorics.Invariants.Bounding

/-!
# Positive pseudointersections and hereditary Cantor FinBW

From the Meeting MAD series, MeetingMADBoundary/FinBW.lean and
FinBWPlus.lean at 78727b12a30679e28900f92eaafa0d370d2252d2.

A P⁺ ideal admits positive convergent restrictions for Cantor sequences.
Failure of hereditary FinBW obstructs following even one branch of any
fixed binary tree of infinite sets with disjoint siblings.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Invariants Forcing

/-- Ordinary convergence of Cantor-coded values on a set of indices. -/
def CantorConvergesOn (c : ℕ → Sacks.Space) (R : Set ℕ) (x : Sacks.Space) : Prop :=
  ∀ k, AlmostSubset R {n | PiNat.res (c n) k = PiNat.res x k}

/-- Cantor form of hereditary FinBW. The positive restriction Q is
quantified over, and convergence is ordinary, not convergence mod J. -/
def HereditaryCantorFinBW (J : SetIdeal ℕ) : Prop :=
  ∀ Q : Set ℕ, Positive J Q → ∀ c : ℕ → Sacks.Space,
    ∃ R ⊆ Q, Positive J R ∧ ∃ x, CantorConvergesOn c R x

/-- Positive pseudointersections (P^+), not the weaker ordinary
finite-fiber weak P-ideal property. -/
def PositivePseudointersections (J : SetIdeal ℕ) : Prop :=
  ∀ A : ℕ → Set ℕ, Antitone A → (∀ n, Positive J (A n)) →
    ∃ R, Positive J R ∧ ∀ n, AlmostSubset R (A n)

def cantCell (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) : Set ℕ :=
  Q ∩ {n | PiNat.res (c n) s.length = s}

theorem cantCell_child_subset (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) (b : Bool) :
    cantCell Q c (b :: s) ⊆ cantCell Q c s := by
  rintro n ⟨hQ,he⟩
  change PiNat.res (c n) (b :: s).length = b :: s at he
  rw [List.length_cons,PiNat.res_succ] at he
  exact ⟨hQ,(List.cons.inj he).2⟩

theorem cantCell_partition (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) :
    cantCell Q c s = cantCell Q c (false :: s) ∪ cantCell Q c (true :: s) := by
  apply Subset.antisymm ?_ (union_subset (cantCell_child_subset Q c s false)
    (cantCell_child_subset Q c s true))
  rintro n ⟨hQ,he⟩
  change PiNat.res (c n) s.length = s at he
  cases hb : c n s.length
  · exact Or.inl ⟨hQ,by
      change PiNat.res (c n) (s.length+1) = false :: s
      rw [PiNat.res_succ,hb,he]⟩
  · exact Or.inr ⟨hQ,by
      change PiNat.res (c n) (s.length+1) = true :: s
      rw [PiNat.res_succ,hb,he]⟩

theorem positive_pseudointersections_hfinbw (J : SetIdeal ℕ) (hJ : Admissible J)
    (hp : PositivePseudointersections J) : HereditaryCantorFinBW J := by
  classical
  intro Q hQ c
  let Good := {s : List Bool // Positive J (cantCell Q c s)}
  have init : Positive J (cantCell Q c []) := by
    simpa [cantCell,PiNat.res_length] using hQ
  have step (s : Good) : ∃ b : Bool, Positive J (cantCell Q c (b :: s.val)) := by
    by_contra! h
    apply s.property
    rw [cantCell_partition]
    exact J.union_small (not_not.mp (h false)) (not_not.mp (h true))
  choose b hb using step
  let q : ℕ → Good := Nat.rec ⟨[],init⟩ (fun _ s => ⟨b s :: s.val,hb s⟩)
  let x : Sacks.Space := fun n => b (q n)
  have he (n : ℕ) : (q n).val = PiNat.res x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [PiNat.res_succ]; exact congrArg (List.cons (x n)) ih
  let A (n : ℕ) := cantCell Q c (q n).val
  have hanti : Antitone A := antitone_nat_of_succ_le (fun n =>
    cantCell_child_subset Q c (q n).val (b (q n)))
  obtain ⟨R,hR,hsub⟩ := hp A hanti (fun n => (q n).property)
  have hsmall : (R \ Q).Finite := (hsub 0).subset (fun _ hz =>
    ⟨hz.1,fun h => hz.2 h.1⟩)
  have hRQ : Positive J (R ∩ Q) := by
    intro hj
    apply hR
    exact J.subset_small (J.union_small hj (hJ.finite_small hsmall)) (fun n hn => by
      by_cases h : n ∈ Q
      · exact Or.inl ⟨hn,h⟩
      · exact Or.inr ⟨hn,h⟩)
  refine ⟨R ∩ Q,inter_subset_right,hRQ,x,?_⟩
  intro k
  have hk := hsub k
  change AlmostSubset R (cantCell Q c (q k).val) at hk
  rw [he] at hk
  apply hk.subset
  intro n hn
  refine ⟨hn.1.1,?_⟩
  intro h
  exact hn.2 (by
    have hv := h.2
    rw [PiNat.res_length] at hv
    exact hv)

/-- A nested binary tree of infinite sets with disjoint siblings. -/
structure BinaryCells where
  held : List Bool → Set ℕ
  infinite : ∀ s, (held s).Infinite
  child_subset : ∀ b s, held (b :: s) ⊆ held s
  sibling_disjoint : ∀ s, Disjoint (held (false :: s)) (held (true :: s))

namespace BinaryCells

theorem level_disjoint (C : BinaryCells) {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) : Disjoint (C.held s) (C.held t) := by
  induction s generalizing t with
  | nil =>
    have he : t = [] := List.length_eq_zero_iff.mp hlen.symm
    exact (hne he.symm).elim
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      by_cases he : s = t
      · subst t
        have hbd : b ≠ d := fun h => hne (h ▸ rfl)
        cases b <;> cases d
        · exact (hbd rfl).elim
        · exact C.sibling_disjoint _
        · exact (C.sibling_disjoint _).symm
        · exact (hbd rfl).elim
      · exact (ih (by simpa using hlen) he).mono (C.child_subset _ _) (C.child_subset _ _)

theorem branch_subset (C : BinaryCells) (x : Sacks.Space) {m n : ℕ} (h : m ≤ n) :
    C.held (PiNat.res x n) ⊆ C.held (PiNat.res x m) := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hn ih =>
    rw [PiNat.res_succ]
    exact (C.child_subset _ _).trans ih

/-- Adversarial injection: the n-th source point is put in the physical
ordinary cell of its own n-bit Cantor code. -/
theorem adversarial_injection (C : BinaryCells) (c : ℕ → Sacks.Space) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ n, f n ∈ C.held (PiNat.res (c n) n) := by
  classical
  have next (n l : ℕ) : ∃ k ∈ C.held (PiNat.res (c n) n), l < k := by
    obtain ⟨k,hk,hge⟩ := infinite_tail_point (C.infinite _) (l+1)
    exact ⟨k,hk,by omega⟩
  choose q hq hge using next
  let a : ℕ → ℕ := Nat.rec (q 0 0) (fun n v => q (n+1) v)
  have ha (n : ℕ) : a n ∈ C.held (PiNat.res (c n) n) := by cases n <;> exact hq _ _
  have hs : StrictMono a := strictMono_nat_of_lt_succ (fun n => hge _ _)
  exact ⟨a,hs.injective,ha⟩

theorem finite_level_agreement (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (x : Sacks.Space) {k n : ℕ} (hkn : k ≤ n) :
    f n ∈ C.held (PiNat.res x k) ↔ PiNat.res (c n) k = PiNat.res x k := by
  have hmem := C.branch_subset (c n) hkn (hf n)
  constructor
  · intro h
    by_contra hn
    have hd := C.level_disjoint (by simp only [PiNat.res_length]) hn
    exact Set.disjoint_left.mp hd hmem h
  · intro h
    rw [← h]
    exact hmem

/-- The pulled-back cell and the Cantor cylinder are literally equal off
the finite initial segment. This is the key fixed-source identity. -/
theorem preimage_cell_modFinite (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (Q : Set ℕ) (x : Sacks.Space) (k : ℕ) :
    AlmostSubset (Q ∩ f ⁻¹' C.held (PiNat.res x k))
      (Q ∩ {n | PiNat.res (c n) k = PiNat.res x k}) ∧
    AlmostSubset (Q ∩ {n | PiNat.res (c n) k = PiNat.res x k})
      (Q ∩ f ⁻¹' C.held (PiNat.res x k)) := by
  constructor
  · apply (finite_lt_nat k).subset
    intro n hn
    by_contra h
    exact hn.2 ⟨hn.1.1,(C.finite_level_agreement hf x (le_of_not_gt h)).1 hn.1.2⟩
  · apply (finite_lt_nat k).subset
    intro n hn
    by_contra h
    exact hn.2 ⟨hn.1.1,(C.finite_level_agreement hf x (le_of_not_gt h)).2 hn.1.2⟩

/-- A single-label follower of all actual ordinary fork choices must
give ordinary convergence of the source code. -/
theorem follower_converges (C : BinaryCells) {c : ℕ → Sacks.Space}
    {f : ℕ → ℕ} (inj : Function.Injective f) (hf : ∀ n, f n ∈ C.held (PiNat.res (c n) n))
    (R : Set ℕ) (x : Sacks.Space)
    (hfollow : ∀ k, AlmostSubset (f '' R) (C.held (PiNat.res x k))) :
    CantorConvergesOn c R x := by
  intro k
  apply ((finite_lt_nat k).union ((hfollow k).preimage inj.injOn)).subset
  intro n hn
  by_cases hk : n < k
  · exact Or.inl hk
  · exact Or.inr ⟨mem_image_of_mem f hn.1,fun h =>
      hn.2 ((C.finite_level_agreement hf x (le_of_not_gt hk)).1 h)⟩

end BinaryCells

/-- If hereditary FinBW fails, every such tree admits a coding injection
on which no positive restriction follows a branch modulo finite sets. -/
theorem non_hfinbw_blocks_followers (J : SetIdeal ℕ) (hJ : ¬ HereditaryCantorFinBW J)
    (C : BinaryCells) :
    ∃ Q : Set ℕ, Positive J Q ∧ ∃ c : ℕ → Sacks.Space, ∃ f : ℕ → ℕ,
      Function.Injective f ∧ (∀ n, f n ∈ C.held (PiNat.res (c n) n)) ∧
      ∀ R ⊆ Q, ∀ x : Sacks.Space,
        (∀ k, AlmostSubset (f '' R) (C.held (PiNat.res x k))) → ¬ Positive J R := by
  classical
  unfold HereditaryCantorFinBW at hJ
  push Not at hJ
  obtain ⟨Q,hQ,c,hn⟩ := hJ
  obtain ⟨f,hi,hf⟩ := C.adversarial_injection c
  refine ⟨Q,hQ,c,f,hi,hf,?_⟩
  intro R hR x hfollow hp
  exact hn R hR hp x (C.follower_converges hi hf R x hfollow)

end InfinitaryCombinatorics.SetIdeal
