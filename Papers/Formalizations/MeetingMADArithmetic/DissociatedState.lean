import Formalizations.MeetingMADArithmetic.Derivative
import Formalizations.MeetingMAD.Cone

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

/-- A countable array whose finite rows eventually have arbitrarily strong
affine dissociation. Its order permits finite-prefix (whole-row) errors. -/
def Dissociated (D : ℕ → Finset ℤ) (A : ℕ → Finset ℤ) : Prop :=
  (∀ n, A n ⊆ D n) ∧ ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, Independent (A n) M

def State (D : ℕ → Finset ℤ) := {A : ℕ → Finset ℤ // Dissociated D A}

def State.bank {D : ℕ → Finset ℤ} (A : State D) : Bank ℤ :=
  fun n => (↑(A.val n) : Set ℤ)

instance (D : ℕ → Finset ℤ) : Preorder (State D) where
  le A B := TailSubset A.bank B.bank
  le_refl A := TailSubset.refl A.bank
  le_trans _ _ _ := TailSubset.trans

def State.empty (D : ℕ → Finset ℤ) : State D :=
  ⟨fun _ => ∅, ⟨fun _ => Finset.empty_subset _,fun M => ⟨0,fun _ _ => empty_independent M⟩⟩⟩

theorem State.admissible {D : ℕ → Finset ℤ} (A : State D) :
    Admissible (fun n => (↑(D n) : Set ℤ)) A.bank :=
  fun n _ hx => A.property.1 n hx

theorem State.small {D : ℕ → Finset ℤ} (A : State D) :
    Small (fun n => cubeRank (D n)) A.bank := by
  obtain ⟨N,hN⟩ := A.property.2 (4 * cost 1)
  refine ⟨cubeCap 1,N,fun n hn => ?_⟩
  apply cubeRank_le
  intro d hd
  exact cube_hull_bound (hN n hn)
    (cube_mono (fun x hx => mem_hull_of_mem (by decide : 1 ≤ 1) hx) hd)

/-- Literal countable upper diagonal. No appeal to a filter or CH. -/
theorem state_chainUpper (D : ℕ → Finset ℤ) : ChainUpper (State D) := by
  classical
  intro a ha
  have ht (m : ℕ) : ∃ N, ∀ n ≥ N, ∀ i ≤ m,
      (a i).val n ⊆ (a m).val n ∧ Independent ((a m).val n) i := by
    have hlocal : ∀ i, ∃ N, ∀ n ≥ N, i ≤ m →
        (a i).val n ⊆ (a m).val n ∧ Independent ((a m).val n) i := by
      intro i
      by_cases hi : i ≤ m
      · obtain ⟨N,hN⟩ := ha hi
        obtain ⟨M,hM⟩ := (a m).property.2 i
        exact ⟨max N M,fun n hn _ => ⟨fun _ hx => hN n (by omega) hx,hM n (by omega)⟩⟩
      · exact ⟨0,fun _ _ h => (hi h).elim⟩
    obtain ⟨N,hN⟩ := finite_tail_bounds _ hlocal m
    exact ⟨N,fun n hn i hi => hN n hn i hi hi⟩
  choose N hN using ht
  let sel (n : ℕ) := Nat.findGreatest (fun m => N m ≤ n) n
  let U (n : ℕ) := (a (sel n)).val n
  have hsel (i n : ℕ) (hn : max i (N i) ≤ n) :
      i ≤ sel n ∧ N (sel n) ≤ n :=
    ⟨Nat.le_findGreatest (by omega) (by omega), Nat.findGreatest_spec (P := fun m => N m ≤ n) (m := i) (by omega) (by omega)⟩
  let u : State D := ⟨U,⟨fun n => (a (sel n)).property.1 n,fun i => ⟨max i (N i),fun n hn => by
    obtain ⟨hi,hN'⟩ := hsel i n hn
    exact (hN (sel n) n hN' i hi).2⟩⟩⟩
  refine ⟨u,fun i => ⟨max i (N i),fun n hn x hx => ?_⟩⟩
  obtain ⟨hi,hN'⟩ := hsel i n hn
  exact (hN (sel n) n hN' i hi).1 hx

/-- A growing cube bank can be hit in arbitrarily late rows while preserving
all eventual dissociation requirements. This bypasses finite Ramsey
closure of the small ideal entirely. -/
theorem state_denseHit (D : ℕ → Finset ℤ) :
    DenseHit (fun n => (↑(D n) : Set ℤ)) (fun n => cubeRank (D n)) (State.bank (D := D)) := by
  classical
  intro A R hR hpos
  have hchoose (m N : ℕ) : ∃ n ≥ N, ∃ x,
      x ∈ R n ∧ Independent (insert x (A.val n)) (m+1) := by
    obtain ⟨M,hM⟩ := A.property.2 (max (m+1) (4 * cost (m+1)))
    obtain ⟨n,hn,hbig⟩ := hpos (cubeCap (m+1)) (max M N)
    have hh : Independent (A.val n) (4 * cost (m+1)) :=
      (hM n (by omega)).mono (le_max_right _ _)
    have hnot : ¬ R n ⊆ Hull (A.val n) (m+1) := by
      intro hs
      have hbound : cubeRank (D n) (R n) ≤ cubeCap (m+1) := by
        apply cubeRank_le
        exact fun d hd => cube_hull_bound hh (cube_mono hs hd)
      exact not_lt_of_ge hbound hbig
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hnot
    exact ⟨n,by omega,x,hx,insert_independent
      ((hM n (by omega)).mono (le_max_left _ _)) (le_refl _) hout (by omega)⟩
  choose row hrow point hpoint hind using hchoose
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun m t => row (m+1) (t+1))
  let arg : ℕ → ℕ := fun m => match m with
    | 0 => 0
    | k+1 => idx k + 1
  let elem (m : ℕ) := point m (arg m)
  have hidx (m : ℕ) : idx m = row m (arg m) := by cases m <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun m => by
    rw [hidx (m+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  have helem (m : ℕ) : elem m ∈ R (idx m) ∧
      Independent (insert (elem m) (A.val (idx m))) (m+1) := by
    rw [hidx]
    exact ⟨hpoint m (arg m), hind m (arg m)⟩
  let U (n : ℕ) : Finset ℤ := @dite (Finset ℤ) (∃ m : ℕ, idx m = n) (Classical.propDecidable _)
    (fun h => insert (elem (Classical.choose h)) (A.val n)) (fun _ => A.val n)
  have hU (m : ℕ) : U (idx m) = insert (elem m) (A.val (idx m)) := by
    unfold U
    split
    · rename_i hh
      have hchoice := Classical.choose_spec hh
      have he : Classical.choose hh = m := hstrict.injective hchoice
      rw [he]
    · rename_i hh
      exact (hh ⟨m,rfl⟩).elim
  have hUno (n : ℕ) (h : ¬ ∃ m, idx m = n) : U n = A.val n := by
    simp [U,h]
  have hAd : ∀ n, U n ⊆ D n := by
    intro n
    rcases Classical.em (∃ m : ℕ, idx m = n) with h | h
    · obtain ⟨m,rfl⟩ := h
      rw [hU]
      exact Finset.insert_subset (hR _ (helem m).1) (A.property.1 _)
    · rw [hUno n h]
      exact A.property.1 n
  have hInd : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, Independent (U n) M := by
    intro M
    obtain ⟨N,hN⟩ := A.property.2 M
    refine ⟨max N (idx M),fun n hn => ?_⟩
    rcases Classical.em (∃ m : ℕ, idx m = n) with h | h
    · obtain ⟨m,rfl⟩ := h
      have hm : M ≤ m := by
        by_contra! hlt
        exact not_lt_of_ge (show idx M ≤ idx m by omega) (hstrict hlt)
      rw [hU]
      exact (helem m).2.mono (by omega)
    · rw [hUno n h]
      exact hN n (by omega)
  let B : State D := ⟨U,⟨hAd,hInd⟩⟩
  refine ⟨B,⟨0,?_⟩,?_⟩
  · intro n hn x hx
    rcases Classical.em (∃ m : ℕ, idx m = n) with h | h
    · obtain ⟨m,rfl⟩ := h
      change x ∈ U (idx m)
      rw [hU]
      exact Finset.mem_insert_of_mem hx
    · change x ∈ U n
      rw [hUno n h]
      exact hx
  · rintro ⟨N,hN⟩
    have hp : N ≤ idx N := hstrict.id_le N
    have hx : elem N ∈ B.bank (idx N) := by
      change elem N ∈ U (idx N)
      rw [hU]
      exact Finset.mem_insert_self _ _
    exact Set.disjoint_left.mp (hN _ hp) (helem N).1 hx

end Formalizations.MeetingMADArithmetic

