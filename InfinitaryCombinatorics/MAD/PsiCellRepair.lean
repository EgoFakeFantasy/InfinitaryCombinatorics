import InfinitaryCombinatorics.MAD.PsiCellUnion

/-!
# Repairing every old cell

Corral Rojas–Rodrigues–Ronchim, Lemma 7.8. Visit each signed
cell cofinally in the natural numbers. Finite traces in the union
all appear by some finite stage; at the next visit there is either
a cover already or a fresh trace, ruling out the latter alternative.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set Filter

variable {A B : Set (Set ℕ)} {P : Set Pair} {C : Set ℕ}

def FixedAt (A B : Set (Set ℕ)) (s : Set ℕ) :=
  (traces A s).Finite → InIdeal A s ∨ ∃ a ∈ traces B s, a ∉ A

theorem System.fixOne (h : System A P) (s : Set ℕ) :
    ∃ B, A ⊆ B ∧ System B P ∧ FixedAt A B s := by
  by_cases ok : (traces A s).Finite ∧ ¬ InIdeal A s
  · have hi : (s \ ⋃₀ traces A s).Infinite := by
      intro fin
      apply ok.2
      exact ⟨_,ok.1,fun _ m => m.1,by rw [← sUnion_eq_biUnion]; exact fin⟩
    obtain ⟨a,hit,new,H⟩ := h.meet hi (residual_orthogonal _ _)
    exact ⟨_,subset_insert _ _,H,fun _ => Or.inr ⟨a,⟨mem_insert _ _,
      by apply hit.mono; exact fun _ m => ⟨m.1.1,m.2⟩⟩,new⟩⟩
  exact ⟨A,Subset.rfl,h,fun fin => Or.inl (by_contra fun bad => ok ⟨fin,bad⟩)⟩

theorem System.union_chain {u : ℕ → Set (Set ℕ)} (h : ∀ n, System (u n) P)
    (m : Monotone u) : System (⋃ n, u n) P := by
  have lower (n) : u n ⊆ ⋃ n, u n := subset_iUnion u n
  refine ⟨⟨(h 0).ad.1.mono (lower 0),?_,?_⟩,countable_iUnion fun n => (h n).ca,
    (h 0).cp,⟨(h 0).tracks.1,?_⟩,(h 0).good.grow (lower 0)⟩
  · intro a ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact (h n).ad.2.1 _ hn
  · intro a ha b hb ne
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (h (max i j)).ad.2.2 _ (m (le_max_left _ _) hi) _ (m (le_max_right _ _) hj) ne
  · intro a ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact (h n).tracks.2 _ hn

theorem System.repair (h : System A P) (C : Set ℕ) :
    ∃ B, A ⊆ B ∧ System B P ∧ Repaired B P C := by
  classical
  obtain ⟨t,ht⟩ := (cells_countable h.cp).exists_eq_range ⟨univ,.all⟩
  let I := {B : Set (Set ℕ) // System B P}
  let s (n : ℕ) := C ∩ t (Nat.unpair n).1
  let step (n : ℕ) (B : I) := B.property.fixOne (s n)
  let w : ℕ → I := Nat.rec (⟨A,h⟩ : I)
    (fun n b => ⟨(step n b).choose,(step n b).choose_spec.2.1⟩)
  let u (n : ℕ) := (w n).val
  have mono : Monotone u := monotone_nat_of_le_succ
    (fun n => (step n (w n)).choose_spec.1)
  let B := ⋃ n, u n
  have lower (n) : u n ⊆ B := subset_iUnion _ _
  refine ⟨B,lower 0,System.union_chain (fun n => (w n).property) mono,?_⟩
  intro r cr fin
  obtain ⟨j,rfl⟩ := (show r ∈ range t by rw [← ht]; exact cr)
  have eventual : ∀ᶠ n in atTop, ∀ a ∈ traces B (C ∩ t j), a ∈ u n := by
    apply fin.eventually_all.mpr
    intro a ma
    obtain ⟨k,hk⟩ := mem_iUnion.mp ma.1
    exact (eventually_ge_atTop k).mono fun _ l => mono l hk
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventual
  let n := Nat.pair j N
  have ok : FixedAt (u n) (u (n+1)) (s n) := (step n (w n)).choose_spec.2.2
  simp only [s,n,Nat.unpair_pair] at ok
  rcases ok (fin.subset fun _ m => ⟨lower n m.1,m.2⟩) with small|⟨a,ma,new⟩
  · exact ideal_grow (lower n) small
  exact (new (hN n (Nat.right_le_pair _ _) a ⟨lower (n+1) ma.1,ma.2⟩)).elim

theorem System.extend (h : System A P) (C : Set ℕ) :
    ∃ B D, A ⊆ B ∧ C ⊆ D ∧ System B (insert (C,D) P) := by
  obtain ⟨B,sub,hb,repair⟩ := h.repair C
  obtain ⟨D,le,done⟩ := hb.extendSide repair
  exact ⟨B,D,sub,le,done⟩

end InfinitaryCombinatorics.MADTheory.PsiRepair
