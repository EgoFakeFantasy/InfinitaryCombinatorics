import Formalizations.CHBracket.GraphResidues
import Mathlib.Data.Set.Card

/-!
# A direct reading of the formulas on two-element subsets

Haoxuan Ye

`Edges X` has exactly the two-element subsets of X as its elements.
The set of colours on A is the ordinary image of `inside A`. Extended
cardinalities ensure that an infinite image cannot pass a finite bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.EdgeImages
open Set Cardinal Constructible.Universe

universe u v
abbrev Edges (X : Type u) := {p : Set X // p.encard = 2}

variable {X : Type u} {K : Type v} {μ : Cardinal.{u}}

def inside (A : Set X) : Set (Edges X) := {p | p.val ⊆ A}

def pair (x y : X) (h : x ≠ y) : Edges X := ⟨{x,y}, encard_pair h⟩

theorem image_eq (c : PairColoring X K) (f : Edges X → K)
    (m : ∀ x y h, c.color x y = f (pair x y h)) (A : Set X) :
    c.colorsOn A = f '' inside A := by
  ext k
  constructor
  · rintro ⟨x,hx,y,hy,ne,rfl⟩
    exact ⟨pair x y ne,pair_subset hx hy,(m x y ne).symm⟩
  rintro ⟨⟨p,h⟩,sub,rfl⟩
  obtain ⟨x,y,ne,rfl⟩ := encard_eq_two.mp h
  obtain ⟨hx,hy⟩ := pair_subset_iff.mp (show {x,y} ⊆ A from sub)
  exact ⟨x,hx,y,hy,ne,m x y ne⟩

/-- The same f works for every subset of vertices. -/
theorem represent (c : PairColoring X K) :
    ∃ f : Edges X → K, ∀ A, c.colorsOn A = f '' inside A := by
  have exists_value : ∀ p : Edges X, ∃ k : K, ∀ x y, p.val = {x,y} → c.color x y = k := by
    rintro ⟨p,h⟩
    obtain ⟨a,b,_,rfl⟩ := encard_eq_two.mp h
    refine ⟨c.color a b,?_⟩
    intro x y he
    rcases pair_eq_pair_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    exact c.symm _ _
  choose f hf using exists_value
  exact ⟨f,image_eq c f fun x y h => hf (pair x y h) x y rfl⟩

theorem extend [Nonempty K] (f : Edges X → K) :
    ∃ c : PairColoring X K, ∀ A, c.colorsOn A = f '' inside A := by
  classical
  let c : PairColoring X K := {
    color := fun x y => if h : x ≠ y then f (pair x y h) else Classical.arbitrary K
    symm := by
      intro x y
      by_cases h : x ≠ y
      · rw [dite_eq_left h,dite_eq_left h.symm]
        exact congrArg f (Subtype.ext (pair_comm x y))
      rw [not_not] at h
      subst y
      rfl }
  refine ⟨c,image_eq c f ?_⟩
  intro x y h
  exact dite_eq_left h

theorem full [Nonempty K] :
    (∃ c : PairColoring X K, AllColors c μ) ↔
    ∃ f : Edges X → K, ∀ A : Set X, #A = μ → f '' inside A = Set.univ := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨f,m⟩ := represent c
    exact ⟨f,fun A e => (m A).symm.trans (eq_univ_of_forall (h A e))⟩
  rintro ⟨f,h⟩
  obtain ⟨c,m⟩ := extend f
  refine ⟨c,?_⟩
  intro A e
  exact eq_univ_iff_forall.mp ((m A).trans (h A e))

theorem two [Nonempty K] (c : PairColoring X K) (A : Set X) :
    (∃ a b, UsesTwo c A a b) ↔ (c.colorsOn A).encard ≤ 2 := by
  constructor
  · rintro ⟨a,b,t⟩
    have sub : c.colorsOn A ⊆ {a,b} := by
      apply subset_pair_iff.mpr
      rintro k ⟨x,hx,y,hy,ne,rfl⟩
      exact t x hx y hy ne
    refine (encard_le_encard sub).trans ((encard_insert_le {b} a).trans ?_)
    rw [encard_singleton,one_add_one_eq_two]
  intro h
  have cover : ∃ a b, c.colorsOn A ⊆ {a,b} := by
    rcases le_or_gt (c.colorsOn A).encard 1 with small|large
    · rcases encard_le_one_iff_eq.mp small with emp|⟨k,e⟩
      · exact ⟨Classical.arbitrary K,Classical.arbitrary K,emp.symm ▸ empty_subset _⟩
      exact ⟨k,k,by rw [e]; simp⟩
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_encard_iff.mp large
    have e := (finite_singleton b).insert a
    exact ⟨a,b,(e.eq_of_subset_of_encard_le (pair_subset ha hb)
      (by rw [encard_pair ne]; exact h)).symm.subset⟩
  obtain ⟨a,b,sub⟩ := cover
  exact ⟨a,b,fun x hx y hy ne => subset_pair_iff.mp sub _ ⟨x,hx,y,hy,ne,rfl⟩⟩

theorem bounded [Nonempty K] : TwoBound X K μ ↔
    ∀ f : Edges X → K, ∃ A : Set X, #A = μ ∧ (f '' inside A).encard ≤ 2 := by
  constructor
  · intro h f
    obtain ⟨c,m⟩ := extend f
    obtain ⟨A,e,t⟩ := h c
    exact ⟨A,e,by rw [← m]; exact (two c A).mp t⟩
  intro h c
  obtain ⟨f,m⟩ := represent c
  obtain ⟨A,e,t⟩ := h f
  exact ⟨A,e,(two c A).mpr (by rw [m]; exact t)⟩

/-- The same function works for all uncountable subsets iff it works
for all subsets of size exactly the first uncountable cardinal. -/
theorem uncountable_iff (f : Edges X → K) :
    (∀ A : Set X, #A = ℵ₁ → f '' inside A = Set.univ) ↔
      ∀ A : Set X, ¬ A.Countable → f '' inside A = Set.univ := by
  constructor
  · intro t A big
    have bound : ℵ₁ ≤ #A := aleph_one_le_iff.mpr (lt_of_not_ge fun le =>
      big (le_aleph0_iff_set_countable.mp le))
    obtain ⟨B,sub,e⟩ := le_mk_iff_exists_subset.mp bound
    have smaller : inside B ⊆ inside A := fun _ h => Set.Subset.trans h sub
    exact eq_univ_of_forall fun k => image_mono smaller (eq_univ_iff_forall.mp (t B e) k)
  exact fun h A e => h A fun ct =>
    aleph0_lt_aleph_one.not_ge (e.ge.trans (le_aleph0_iff_set_countable.mpr ct))

theorem question_on_pairs :
    V.{0}.SatisfiesSentence Object.Unordered.question ↔
    (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ f : Edges OmegaTwo → ℕ,
      ∀ A : Set OmegaTwo, #A = ℵ₁ → f '' inside A = Set.univ) := by
  rw [Native.literal,Question,bracketArrow_iff size_two mk_nat,not_pairBracket_iff,full]

theorem strong_on_uncountable :
    V.{0}.SatisfiesSentence Object.Unordered.strong ↔
    ∃ f : Edges OmegaTwo → ℕ, ∀ A : Set OmegaTwo, ¬ A.Countable → f '' inside A = Set.univ := by
  rw [Native.literal_strong,bracketArrow_iff size_two mk_nat,not_pairBracket_iff,full]
  exact exists_congr fun f => uncountable_iff f

theorem finite_on_pairs :
    V.{0}.SatisfiesSentence Object.Unordered.finite ↔
    ∀ d : ℕ, 0 < d → ∀ f : Edges OmegaTwo → Fin d, ∃ A : Set OmegaTwo,
      #A = ℵ₁ ∧ (f '' inside A).encard ≤ 2 := by
  rw [Native.literal_finite,FiniteBound]
  exact forall_congr' fun d => forall_congr' fun hd => by
    let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    exact bounded

theorem binary_on_pairs :
    V.{0}.SatisfiesSentence Object.Unordered.binary ↔
    ∃ f : Edges OmegaTwo → Bool, ∀ A : Set OmegaTwo, #A = ℵ₁ → f '' inside A = Set.univ := by
  rw [Native.literal_binary,bracketArrow_iff size_two mk_bool,not_pairBracket_iff,full]

theorem residues_on_pairs :
    V.{0}.SatisfiesSentence Object.Unordered.missingClass ↔
    ∀ f : Edges OmegaTwo → ℕ, ∃ A : Set OmegaTwo, #A = ℵ₁ ∧
      ∃ r : Fin 3, ∀ q : ℕ, 3*q+r.val ∉ f '' inside A := by
  rw [Native.literal_residues]
  constructor
  · intro h f
    obtain ⟨c,m⟩ := extend f
    obtain ⟨A,e,r,t⟩ := h c
    exact ⟨A,e,r,fun q => by rw [← m]; exact t q⟩
  intro h c
  obtain ⟨f,m⟩ := represent c
  obtain ⟨A,e,r,t⟩ := h f
  exact ⟨A,e,r,fun q => by rw [PairColoring.Omits,m]; exact t q⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.EdgeImages
