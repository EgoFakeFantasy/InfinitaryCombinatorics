import InfinitaryCombinatorics.MAD.Psi
import InfinitaryCombinatorics.Invariants.Classical

/-!
# Star selection on the family space

Tsaban, *Combinatorial aspects of selective star covering properties in
Ψ-spaces* (arXiv:1405.7208v3), §1. The tests use arbitrary open covers,
not just covers given by tails. Strong selection chooses finitely many
points. Ordinary selection chooses finitely many members of the cover.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants

inductive Test
  | menger
  | hurewicz

/-- The point must be covered at least once, respectively eventually. -/
def Hit : Test → (ℕ → Prop) → Prop
  | .menger, P => ∃ n, P n
  | .hurewicz, P => ∃ N, ∀ n ≥ N, P n

/-- A simultaneous countertest must defeat every inning, respectively
arbitrarily late innings. -/
def Block : Test → (ℕ → Prop) → Prop
  | .menger, P => ∀ n, P n
  | .hurewicz, P => ∀ N, ∃ n ≥ N, P n

variable {d : Test} {P Q : ℕ → Prop}

theorem Hit.mono (h : Hit d P) (k : ∀ n, P n → Q n) : Hit d Q := by
  cases d with
  | menger => obtain ⟨n,m⟩ := h; exact ⟨n,k n m⟩
  | hurewicz => obtain ⟨N,m⟩ := h; exact ⟨N,fun n hn => k n (m n hn)⟩

theorem Block.mono (h : Block d P) (k : ∀ n, P n → Q n) : Block d Q := by
  cases d with
  | menger => exact fun n => k n (h n)
  | hurewicz =>
    intro N
    obtain ⟨n,l,m⟩ := h N
    exact ⟨n,l,k n m⟩

theorem Block.often (h : Block d P) (N : ℕ) : ∃ n ≥ N, P n := by
  cases d with
  | menger => exact ⟨N,le_rfl,h N⟩
  | hurewicz => exact h N

theorem Block.contra (h : Block d P) (k : Hit d Q) (bad : ∀ n, P n → Q n → False) :
    False := by
  cases d with
  | menger => obtain ⟨n,m⟩ := k; exact bad n (h n) m
  | hurewicz =>
    obtain ⟨N,l⟩ := k
    obtain ⟨n,t,m⟩ := h N
    exact bad n m (l n t)

theorem hit_of_tail (d : Test) (N : ℕ) (h : ∀ n ≥ N, P n) : Hit d P := by
  cases d with
  | menger => exact ⟨N,h N le_rfl⟩
  | hurewicz => exact ⟨N,h⟩

variable {X : Type} [TopologicalSpace X]

def Covers (U : ℕ → Set (Set X)) : Prop :=
  (∀ n, ∀ V ∈ U n, IsOpen V) ∧ ∀ n x, ∃ V ∈ U n, x ∈ V

def InStar (x : X) (U : Set (Set X)) (D : Set X) : Prop :=
  ∃ V ∈ U, x ∈ V ∧ (V ∩ D).Nonempty

def Strong (d : Test) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), Covers U →
    ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧ ∀ x, Hit d fun n => InStar x (U n) (F n)

def Ordinary (d : Test) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), Covers U →
    ∃ F : ℕ → Set (Set X), (∀ n, (F n).Finite) ∧ (∀ n, F n ⊆ U n) ∧
      ∀ x, Hit d fun n => InStar x (U n) (⋃₀ F n)

theorem Strong.ordinary (h : Strong d X) : Ordinary d X := by
  intro U c
  obtain ⟨F,fin,ok⟩ := h U c
  choose G inU contains using c.2
  refine ⟨fun n => G n '' F n,fun n => (fin n).image _,?_,fun x => (ok x).mono ?_⟩
  · rintro n _ ⟨y,_,rfl⟩
    exact inU n y
  rintro n ⟨V,v,m,y,i,j⟩
  exact ⟨V,v,m,y,i,_,mem_image_of_mem _ j,contains n y⟩

variable {A : Set (Set ℕ)} {U : ℕ → Set (Set (PsiSpace A))}

def row (f : A → ℕ → ℕ) (n : ℕ) (a : A) : Set ℕ :=
  {m ∈ a.val | f a n ≤ m}

def hood (f : A → ℕ → ℕ) (n : ℕ) (a : A) : Set (PsiSpace A) :=
  {point a} ∪ nat '' row f n a

/-- Singletons are needed only where the tails fail to cover. -/
def canonical (f : A → ℕ → ℕ) (n : ℕ) : Set (Set (PsiSpace A)) :=
  range (hood f n) ∪ {V | ∃ m, V = {nat m} ∧ ∀ a, nat m ∉ hood f n a}

theorem point_hood {f : A → ℕ → ℕ} {n : ℕ} {a b : A} :
    point a ∈ hood f n b ↔ a = b := by simp [hood]

theorem nat_hood {f : A → ℕ → ℕ} {n m : ℕ} {a : A} :
    nat m ∈ hood f n a ↔ m ∈ row f n a := by simp [hood]

theorem canonical_covers (f : A → ℕ → ℕ) : Covers (canonical f) := by
  constructor
  · rintro n V (⟨a,rfl⟩ | ⟨m,rfl,_⟩)
    · intro b hb
      obtain rfl := point_hood.mp hb
      apply (finite_lt_nat (f b n)).subset
      rintro m ⟨ha,hn⟩
      exact lt_of_not_ge fun l => hn (nat_hood.mpr ⟨ha,l⟩)
    · exact isOpen_singleton_nat _
  rintro n (m|a)
  · by_cases e : ∃ a, nat m ∈ hood f n a
    · obtain ⟨a,ha⟩ := e
      exact ⟨_,Or.inl (mem_range_self a),ha⟩
    exact ⟨{nat m},Or.inr ⟨m,rfl,fun a h => e ⟨a,h⟩⟩,rfl⟩
  exact ⟨_,Or.inl (mem_range_self a),point_hood.mpr rfl⟩

theorem canonical_point {f : A → ℕ → ℕ} {n : ℕ} {a : A} {V : Set (PsiSpace A)}
    (mv : V ∈ canonical f n) (m : point a ∈ V) : V = hood f n a := by
  rcases mv with ⟨b,rfl⟩ | ⟨k,rfl,_⟩
  · rw [point_hood.mp m]
  cases (show point a = nat k from m)

theorem Covers.refine_rows (h : Covers U) :
    ∃ (V : ℕ → A → Set (PsiSpace A)) (f : A → ℕ → ℕ),
      (∀ n a, V n a ∈ U n) ∧ ∀ n a, hood f n a ⊆ V n a := by
  choose V mv hv using fun n a => h.2 n (point a)
  have bound (a : A) (n : ℕ) : ∃ k : ℕ, ∀ m ∈ a.val, k ≤ m → nat m ∈ V n a := by
    obtain ⟨k,hk⟩ := (h.1 n _ (mv n a) a (hv n a)).bddAbove
    exact ⟨k+1,fun m ma l => by_contra fun bad => (hk ⟨ma,bad⟩).not_gt l⟩
  choose f hf using bound
  refine ⟨V,f,mv,?_⟩
  rintro n a x (e | ⟨m,⟨ma,l⟩,rfl⟩)
  · exact (show x = point a from e).symm ▸ hv n a
  exact hf a n _ ma l

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
