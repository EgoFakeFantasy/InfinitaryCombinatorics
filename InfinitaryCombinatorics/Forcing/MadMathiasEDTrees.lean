import InfinitaryCombinatorics.Forcing.MadMathiasED

/-!
# Mathias-like names and the positive trees of the original filter

The conclusion in Chodounský–Guzmán–Hrušák, Theorem 20, is stated for F.
The finite-block conclusion of the preceding file implies that literal
statement by passing to singleton blocks. We use the existing convention
for finite prefixes, so the test specializes directly to trees for a MAD
ideal. We make no assertion about models of weak choice or iterations.
-/
namespace InfinitaryCombinatorics

open Set Forcing.MadMiller

namespace SetIdeal

open LiftTree

theorem FinRamsey.base {J : SetIdeal ℕ} (h : J.FinRamsey)
    {T : Set (List ℕ)} (root : [] ∈ T)
    (closed : ∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T)
    (branch : ∀ s ∈ T, J.Positive {i | i :: s ∈ T}) :
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ T) ∧ J.Positive (range x) := by
  classical
  let d (u : Finset ℕ) := u.sup id
  have one (i : ℕ) : d {i} = i := by simp [d]
  let U := {t : List (Finset ℕ) | t.map d ∈ T ∧ ∀ u ∈ t, ∃ i, u = {i}}
  have tree : Branching J U := by
    refine ⟨⟨root,by simp⟩,?_,?_⟩
    · rintro s t ht ⟨a,rfl⟩
      exact ⟨closed ht.1 ⟨a.map d,by simp⟩,
        fun u hu => ht.2 u (List.mem_append_right _ hu)⟩
    intro s hs
    constructor
    · rintro _ ⟨u,mu,rfl⟩
      obtain ⟨i,rfl⟩ := mu.2 u List.mem_cons_self
      exact ⟨Finset.finite_toSet _,i,by simp⟩
    intro b hb
    have pos := branch _ hs.1
    have ex : ∃ i, i :: s.map d ∈ T ∧ i ∉ b := by
      by_contra! no
      exact pos (J.subset_small hb fun i hi => no _ hi)
    obtain ⟨i,m,neg⟩ := ex
    refine ⟨_,⟨{i},⟨by simpa only [List.map_cons,one] using m,?_⟩,rfl⟩,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|l
      · exact ⟨_,rfl⟩
      exact hs.2 _ l
    · apply disjoint_left.mpr
      intro j hj hb
      have e : j = i := by simpa using hj
      exact neg (e ▸ hb)
  obtain ⟨x,px,hx⟩ := h U tree
  let y (n : ℕ) := d (x n)
  have eq (n : ℕ) : (history x n).map d = path y n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history,List.map_cons,ih]; rfl
  refine ⟨y,fun n => (eq n) ▸ (px n).1,fun small => ?_⟩
  obtain ⟨_,⟨n,rfl⟩,dis⟩ := hx.2 _ small
  obtain ⟨i,ei⟩ := (px (n+1)).2 (x n) List.mem_cons_self
  exact disjoint_left.mp dis (show y n ∈ (x n : Set ℕ) by
    change d (x n) ∈ x n
    rw [ei,one]
    simp) (mem_range_self _)

end SetIdeal

namespace Forcing.MadMathias

open SetIdeal EDDestruction

/-- Theorem 20 with its original conclusion on individual natural
numbers. The finite-set assertion needs no separate hypothesis. -/
theorem MathiasLike.base {B : Type} [CompleteBooleanAlgebra B] {J : SetIdeal ℕ}
    {z : ℕ → B} (h : MathiasLike J z) (hj : J.Admissible)
    (no : ¬ ∃ v : ℕ → ℕ → B, PartitionName v ∧ allOld v = ⊤)
    {T : Set (List ℕ)} (root : [] ∈ T)
    (closed : ∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T)
    (branch : ∀ s ∈ T, J.Positive {i | i :: s ∈ T}) :
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ T) ∧ J.Positive (range x) :=
  (h.ramsey hj no).base root closed branch

/-- In particular, a tree witnessing failure of ⁺-Ramsey for a MAD
family supplies the ED side of the dichotomy for the *dual filter*. -/
theorem adds_ed_of_tree {A : Set (Set ℕ)} (proper : ¬ InIdeal A univ)
    {T : Set (List ℕ)} (root : [] ∈ T)
    (closed : ∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T)
    (branch : ∀ s ∈ T, ¬ InIdeal A {i | i :: s ∈ T})
    (fail : ∀ x : ℕ → ℕ, (∀ n, path x n ∈ T) → InIdeal A (range x)) :
    ∃ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v ∧ allOld v = ⊤ := by
  apply (value_like A).adds_ed
  intro sel
  have hj : (generatedIdeal A).Admissible :=
    ⟨proper,fun i => inIdeal_of_finite _ (finite_singleton i)⟩
  obtain ⟨x,hx,neg⟩ := (sel.ramsey hj).base root closed branch
  exact neg (fail x hx)

end Forcing.MadMathias

end InfinitaryCombinatorics
