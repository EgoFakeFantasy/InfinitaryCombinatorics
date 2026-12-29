import InfinitaryCombinatorics.MAD.SimultaneousRows
import InfinitaryCombinatorics.MAD.Analytic

/-!
# A Cantor family of simultaneous positive pseudointersections

Use all binary strings of length n as the options on level n.
Every point of ℕ belongs to at most one cell, so membership in the
selected union is decided by a single finite prefix.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants

variable {I : Type} {K : I → SetIdeal ℕ} {D : ℕ → Set ℕ}

namespace DisjointChoices

abbrev Words (n : ℕ) := Fin n → Bool

def initial (x : ℕ → Bool) (n : ℕ) : Words n := fun j => x j.val

theorem initial_continuous (n : ℕ) : Continuous (fun x => initial x n) :=
  continuous_pi fun j => continuous_apply j.val

theorem initial_distinct {x y : ℕ → Bool} (ne : x ≠ y) :
    {n | initial x n = initial y n}.Finite := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  apply (finite_Iic k).subset
  intro n mem
  exact mem_Iic.mpr (le_of_not_gt fun lt =>
    hk (congrFun (show initial x n = initial y n from mem) ⟨k,lt⟩))

variable {W : ∀ n, Words n → Set ℕ} (h : DisjointChoices K D W)
include h

theorem continuous_branches :
    ∃ Φ : (ℕ → Bool) → ℕ → Bool, Continuous Φ ∧
      ∀ x, {i | Φ x i = true} = ⋃ n, W n (initial x n) := by
  classical
  let Φ (x : ℕ → Bool) (i : ℕ) := decide (i ∈ ⋃ n, W n (initial x n))
  refine ⟨Φ,continuous_pi fun i => ?_,fun x => by ext i; simp [Φ]⟩
  by_cases used : ∃ n a, i ∈ W n a
  · obtain ⟨n,a,ha⟩ := used
    have eq : (fun x => Φ x i) = (fun u : Words n => decide (u = a)) ∘
        (fun x => initial x n) := by
      funext x
      have iff : i ∈ (⋃ m, W m (initial x m)) ↔ initial x n = a := by
        constructor
        · intro hit
          obtain ⟨m,hm⟩ := mem_iUnion.mp hit
          have e := h.separate m _ n _ i hm ha
          have same : m = n := congrArg Sigma.fst e
          subst m
          exact eq_of_heq (Sigma.mk.inj e).2
        intro e
        exact mem_iUnion.mpr ⟨n,by rw [e]; exact ha⟩
      simp only [Φ,Function.comp_apply,iff]
    rw [eq]
    exact continuous_of_discreteTopology.comp (initial_continuous n)
  have eq : (fun x => Φ x i) = fun _ => false := by
    funext x
    have out : i ∉ ⋃ n, W n (initial x n) := by
      intro hit
      obtain ⟨n,m⟩ := mem_iUnion.mp hit
      exact used ⟨n,_,m⟩
    exact decide_eq_false out
  rw [eq]
  exact continuous_const

end DisjointChoices

/-- The same injection has range of size continuum and codes a
compact family of ordinary almost disjoint pseudointersections. -/
theorem perfect_diagonals (dec : Antitone D) (size : #I < min dominatingNumber reapingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) (ad : ∃ i, Admissible (K i)) :
    ∃ (F : (ℕ → Bool) → Set ℕ) (Φ : (ℕ → Bool) → ℕ → Bool),
      Continuous Φ ∧ Function.Injective Φ ∧ (∀ x, {a | Φ x a = true} = F x) ∧
      #(range F) = 𝔠 ∧ ADFamily (range F) ∧
      ∀ Z ∈ range F, Z ⊆ D 0 ∧ (∀ n, AlmostSubset Z (D n)) ∧ ∀ i, Positive (K i) Z := by
  obtain ⟨i,ok⟩ := ad
  obtain ⟨W,h⟩ := simultaneous_choices dec size packs DisjointChoices.Words
  obtain ⟨Φ,cont,read⟩ := h.continuous_branches
  let F (x : ℕ → Bool) := ⋃ n, W n (DisjointChoices.initial x n)
  have inf (x) : (F x).Infinite := fun fin =>
    h.live (DisjointChoices.initial x) i (ok.finite_small fin)
  have thin {x y} (ne : x ≠ y) : (F x ∩ F y).Finite :=
    h.finite_inter _ _ (DisjointChoices.initial_distinct ne)
  have inj : Function.Injective F := by
    intro x y eq
    by_contra ne
    exact inf y (by simpa only [eq,inter_self] using thin ne)
  have card : #(ℕ → Bool) = 𝔠 := by
    simp only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0]
  refine ⟨F,Φ,cont,?_,read,(mk_range_eq F inj).trans card,
    ⟨forall_mem_range.mpr inf,?_⟩,?_⟩
  · intro x y eq
    apply inj
    exact (read x).symm.trans ((congrArg (fun f : ℕ → Bool => {a | f a = true}) eq).trans (read y))
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne
    exact thin fun e => ne (congrArg F e)
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b⟩ := h.diagonal dec (DisjointChoices.initial x)
  exact ⟨a,b,h.live _⟩

theorem continuum_diagonals (dec : Antitone D) (size : #I < min dominatingNumber reapingNumber)
    (packs : ∀ i, DiagonalPackets (K i) D) (ad : ∃ i, Admissible (K i)) :
    ∃ A : Set (Set ℕ), #A = 𝔠 ∧ ADFamily A ∧
      ∀ Z ∈ A, Z ⊆ D 0 ∧ (∀ n, AlmostSubset Z (D n)) ∧ ∀ i, Positive (K i) Z := by
  obtain ⟨F,_,_,_,_,card,ha,live⟩ := perfect_diagonals dec size packs ad
  exact ⟨_,card,ha,live⟩

end InfinitaryCombinatorics.SetIdeal
