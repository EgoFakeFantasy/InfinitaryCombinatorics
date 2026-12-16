import InfinitaryCombinatorics.Invariants.CategoryBounds

/-! Pack finitely many possible pattern tables into one window. Its length
depends only on the bound on endpoints and the number of candidates. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open Set

def stop (g : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => hull g (stop g n j) + 1

theorem stop_lt (g : ℕ → ℕ) (n) : StrictMono (stop g n) :=
  strictMono_nat_of_lt_succ fun _ => by rw [stop]; exact Nat.lt_succ_of_le (le_max_left _ _)

private theorem pack (g : ℕ → ℕ) (n : ℕ) (P : ℕ → Pattern) (S : Finset ℕ) :
    ∃ y : Real₂, ∀ a ∈ S, ∃ i ≥ n, i < stop g n S.card ∧ g i < stop g n S.card ∧
      Hit y (P a i) i (g i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨z,hz⟩ := ih
    let t := stop g n S.card
    have htn : n ≤ t := (stop_lt g n).monotone (Nat.zero_le S.card)
    have ht : t < stop g n (S.card + 1) := stop_lt g n (Nat.lt_succ_self _)
    have hg : g t < stop g n (S.card + 1) := Nat.lt_succ_of_le (le_hull g le_rfl)
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨fun j => if j < t then z j else P a t j,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨t,htn,ht,hg,fun j hj _ => if_neg hj.not_gt⟩
    · obtain ⟨i,hi,h1,h2,hh⟩ := hz b hb
      exact ⟨i,hi,h1.trans ht,h2.trans ht,fun j hj hj' =>
        (if_pos (hj'.trans_lt h2)).trans (hh j hj hj')⟩

/-- Finite tables have natural number codes. No global enumeration of reals
is needed. -/
private theorem tables (m : ℕ) : ∃ enc : Pattern → ℕ, ∃ dec : ℕ → Pattern,
    ∀ p i j, i < m → j < m → dec (enc p) i j = p i j := by
  classical
  let T := Fin m → Fin m → Bool
  obtain ⟨e,he⟩ := Countable.exists_injective_nat T
  let cut (p : Pattern) : T := fun i j => p i j
  let read (a i j : ℕ) := if hi : i < m then
      if hj : j < m then Function.invFun e a ⟨i,hi⟩ ⟨j,hj⟩ else false
    else false
  refine ⟨fun p => e (cut p),read,fun p i j hi hj => ?_⟩
  simp only [read,dif_pos hi,dif_pos hj,Function.leftInverse_invFun he (cut p)]
  rfl

theorem pack_patterns (g w : ℕ → ℕ) :
    ∃ enc : Pattern → ℕ → ℕ, ∀ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ w n) →
      ∃ B : Set Real₂, category.Small (· ∈ B) ∧ ∀ p f, EventuallyLE f g →
        (∃ N, ∀ n ≥ N, enc p n ∈ S n) → avoid p f ⊆ B := by
  let m (n) := stop g n (w n)
  choose e d hd using fun n => tables (m n)
  refine ⟨fun p n => e n p,fun S hs => ?_⟩
  choose y hy using fun n => pack g n (d n) (S n)
  refine ⟨avoid y m,avoid_small _ _,?_⟩
  intro p f hf he x hx
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := he
  obtain ⟨c,hc⟩ := hx
  refine ⟨max a (max b c),fun n hn hh => ?_⟩
  obtain ⟨i,hi,h1,h2,h3⟩ := hy n (e n p) (hb n (by omega))
  have ht : stop g n (S n).card ≤ m n := (stop_lt g n).monotone (hs n)
  apply hc i (by omega)
  intro j hj hj'
  have hjg := hj'.trans (ha i (by omega))
  have hjm := hjg.trans_lt (h2.trans_le ht)
  exact (hh j (hi.trans hj) hjm.le).trans
    ((h3 j hj hjg).trans (hd n p i j (h1.trans_le ht) hjm))

end InfinitaryCombinatorics.Invariants.Cichon
