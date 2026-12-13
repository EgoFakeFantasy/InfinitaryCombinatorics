import InfinitaryCombinatorics.Principles.Sealing

/-! Countable approximations to a binary tree. A node is its height and
the set of coordinates carrying a one. At a countable stage, a branch
can be grown through any earlier node using only earlier levels. -/
namespace InfinitaryCombinatorics.SuslinConstruction
open Set
universe u
variable {X : Type u} [LinearOrder X]

def Extends (p q : X × Set X) := p.1 ≤ q.1 ∧ q.2 ∩ Iio p.1 = p.2

theorem Extends.trans {p q r : X × Set X} (h : Extends p q) (k : Extends q r) :
    Extends p r := by
  refine ⟨h.1.trans k.1,?_⟩
  calc
    _ = (r.2 ∩ Iio q.1) ∩ Iio p.1 := by
      rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio h.1)]
    _ = _ := by rw [k.2,h.2]

theorem Extends.sub {p q : X × Set X} (h : Extends p q) : p.2 ⊆ q.2 :=
  h.2 ▸ inter_subset_left

def Ready (x : X) (P : Set (X × Set X)) :=
  P.Countable ∧
  (∀ p ∈ P, p.1 < x ∧ p.2 ⊆ Iio p.1) ∧
  (∀ i < x, ∃ s, (i,s) ∈ P) ∧
  (∀ p ∈ P, ∀ i < p.1, (i,p.2 ∩ Iio i) ∈ P) ∧
  ∀ p ∈ P, ∀ i < x, p.1 < i → ∃ s, (i,s) ∈ P ∧ Extends p (i,s)

def Path (x : X) (P : Set (X × Set X)) (b : Set X) :=
  b ⊆ Iio x ∧ ∀ i < x, (i,b ∩ Iio i) ∈ P

variable {x : X} {P : Set (X × Set X)}

theorem Ready.grow (h : Ready x P) (hx : (Iio x).Countable) {p} (hp : p ∈ P) :
    ∃ b, Path x P b ∧ b ∩ Iio p.1 = p.2 := by
  classical
  obtain ⟨_,valid,_,down,up⟩ := h
  obtain ⟨f,hf⟩ := hx.exists_eq_range ⟨_,(valid p hp).1⟩
  have he (q : P) (n : ℕ) : ∃ r : P, Extends q.val r.val ∧ f n ≤ r.val.1 := by
    rcases le_or_gt (f n) q.val.1 with e|e
    · exact ⟨q,⟨le_rfl,inter_eq_self_of_subset_left (valid _ q.property).2⟩,e⟩
    have hl : f n ∈ Iio x := by rw [hf]; exact mem_range_self _
    obtain ⟨s,hs,ht⟩ := up _ q.property _ hl e
    exact ⟨⟨_,hs⟩,ht,le_rfl⟩
  choose next hn hn' using he
  let a : ℕ → P := Nat.rec (motive := fun _ => P) ⟨p,hp⟩ (fun n q => next q n)
  have mono (i j : ℕ) (e : i ≤ j) : Extends (a i).val (a j).val := by
    induction j, e using Nat.le_induction with
    | base => exact ⟨le_rfl,inter_eq_self_of_subset_left (valid _ (a i).property).2⟩
    | succ j _ ih => exact ih.trans (hn (a j) j)
  let b : Set X := ⋃ n, (a n).val.2
  have eq (i : ℕ) : b ∩ Iio (a i).val.1 = (a i).val.2 := by
    apply Subset.antisymm
    · rintro y ⟨hy,hl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      rcases le_total i j with l|l
      · rw [← (mono _ _ l).2]
        exact ⟨hj,hl⟩
      · exact (mono _ _ l).sub hj
    · exact subset_inter (subset_iUnion (fun n => (a n).val.2) i) (valid _ (a i).property).2
  refine ⟨b,⟨?_,?_⟩,eq 0⟩
  · apply iUnion_subset
    intro i
    exact (valid _ (a i).property).2.trans (Iio_subset_Iio (valid _ (a i).property).1.le)
  · intro i hi
    obtain ⟨n,rfl⟩ := (show i ∈ range f by rw [← hf]; exact hi)
    have l : f n ≤ (a (n+1)).val.1 := hn' (a n) n
    rcases l.eq_or_lt with e|e
    · rw [e,eq (n+1)]; exact (a (n+1)).property
    · have h := down _ (a (n+1)).property _ e
      rwa [← eq (n+1),inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio e.le)] at h

end InfinitaryCombinatorics.SuslinConstruction
