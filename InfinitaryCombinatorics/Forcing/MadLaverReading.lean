import InfinitaryCombinatorics.Forcing.MadLaverTrace

/-!
# Reading a path escaping every old Laver-null generator

Address a dominating real by nodes rather than by heights. For each
old generator its threshold is still a single ground function on the
addresses. The real obtained by following these digits is read using
only finite Boolean decisions.
-/
namespace InfinitaryCombinatorics.Forcing.MadLaver
open Set
open MadMiller (path path_length Often)

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → ℕ → B}
  {e : List ℕ → ℕ}

/-- Read the digit indexed by the whole previous prefix. -/
noncomputable def cell (v : ℕ → ℕ → B) (e : List ℕ → ℕ) : List ℕ → B
  | [] => ⊤
  | i :: s => cell v e s ⊓ v (e s) i

theorem cell_total (hv : PartitionName v) (e : List ℕ → ℕ) (n : ℕ) :
    (⨆ s : List ℕ, ⨆ _ : s.length = n, cell v e s) = ⊤ := by
  induction n with
  | zero => exact top_unique (le_iSup_of_le [] (le_iSup_of_le rfl le_rfl))
  | succ n ih =>
    apply top_unique
    refine ih.ge.trans (iSup_le fun s => iSup_le fun eq => ?_)
    rw [← inf_top_eq (cell v e s),← hv.1 (e s),inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le (i :: s)
      (le_iSup_of_le (congrArg Nat.succ eq) le_rfl)

/-- Realize countably many hit tests as a *ground* path. The Boolean
values used are a decreasing sequence of nonzero finite decisions;
there is no assertion that their countable infimum is nonzero. -/
theorem realize (hv : PartitionName v) (nz : p ≠ ⊥)
    {W : Set (List ℕ)}
    (hit : ∀ q ≤ p, q ≠ ⊥ → ∀ n, ∃ s ∈ W, n ≤ e s ∧ q ⊓ cell v e s ≠ ⊥) :
    ∃ y : ℕ → ℕ, (∀ n, p ⊓ v n (y n) ≠ ⊥) ∧
      ∀ n, ∃ s ∈ W, n ≤ e s ∧ walk (y ∘ e) s.length = s := by
  classical
  let Q := {r : B // r ≠ ⊥ ∧ r ≤ p}
  have step (n : ℕ) (r : Q) :
      ∃ t : Q, t.val ≤ r.val ∧ (∃ s ∈ W, n ≤ e s ∧ t.val ≤ cell v e s) ∧
        ∃ i, t.val ≤ v n i := by
    obtain ⟨s,hs,le,h⟩ := hit r.val r.property.2 r.property.1 n
    obtain ⟨i,hi⟩ := hv.possible h n
    exact ⟨⟨_,hi,(inf_le_left.trans inf_le_left).trans r.property.2⟩,
      inf_le_left.trans inf_le_left,⟨s,hs,le,inf_le_left.trans inf_le_right⟩,i,inf_le_right⟩
  choose nxt hn using step
  let q : ℕ → Q := Nat.rec (motive := fun _ => Q) ⟨p,nz,le_rfl⟩ nxt
  have anti : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le fun n => (hn n (q n)).1
  choose y hy using fun n => (hn n (q n)).2.2
  have digit (r i a : ℕ) (l : (q r).val ≤ v i a) : y i = a := by
    by_contra ne
    have hi : (q (i+1)).val ≤ v i (y i) := hy i
    exact (q (max r (i+1))).property.1 (bot_unique ((le_inf
      ((anti (le_max_right r (i+1))).trans hi) ((anti (le_max_left r (i+1))).trans l)).trans_eq
      (hv.2 i _ _ ne)))
  have read (r : ℕ) (s : List ℕ) (l : (q r).val ≤ cell v e s) :
      walk (y ∘ e) s.length = s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.length_cons,walk,ih (l.trans inf_le_left),Function.comp_apply,
        digit r _ _ (l.trans inf_le_right)]
  refine ⟨y,fun n z => (q (n+1)).property.1 (bot_unique
    ((le_inf (q (n+1)).property.2 (hy n)).trans_eq z)),fun n => ?_⟩
  obtain ⟨s,hs,h,l⟩ := (hn n (q n)).2.1
  exact ⟨s,hs,h,read (n+1) s l⟩

/-- Uniformly decoding the hit tests, the resulting path belongs to
the infinite-visit Gδ and lies outside the proposed generator. -/
theorem hit_conflict (hv : PartitionName v) (nz : p ≠ ⊥)
    (large : ∀ s : List ℕ, s.length ≤ e s)
    {W : Set (List ℕ)} {g : Test} (small : {x | Often W x} ⊆ guessed g)
    {k : ℕ} (above : ∀ s, k ≤ e s → ∀ i, p ⊓ v (e s) i ≠ ⊥ → g s ≤ i)
    (hit : ∀ q ≤ p, q ≠ ⊥ → ∀ n, ∃ s ∈ W, n ≤ e s ∧ q ⊓ cell v e s ≠ ⊥) : False := by
  obtain ⟨y,hy,read⟩ := realize hv nz hit
  let t := y ∘ e
  let x (i : ℕ) := t (walk t i)
  have often : Often W x := by
    intro n
    obtain ⟨b,hb⟩ := ((finite_lt_nat n).image (fun i => e (walk t i))).bddAbove
    obtain ⟨s,hs,le,eq⟩ := read (b+1)
    have bound : n ≤ s.length := by
      by_contra! h
      exact Nat.not_succ_le_self b (le.trans (hb ⟨s.length,h,congrArg e eq⟩))
    exact ⟨s.length,bound,by
      rw [show path x s.length = s from (walk_eq t s.length).symm.trans eq]
      exact hs⟩
  obtain ⟨j,hj,low⟩ := small often k
  have l : k ≤ e (walk t j) := hj.trans ((show j = (walk t j).length by
    rw [walk_eq,path_length]).le.trans (large _))
  change t (walk t j) < g (path x j) at low
  rw [show path x j = walk t j from (walk_eq t j).symm] at low
  exact low.not_ge (above _ l _ (hy _))

end InfinitaryCombinatorics.Forcing.MadLaver
