import InfinitaryCombinatorics.Forcing.Boolean.Baire

/-! Eventual domination on the model's own omega. The formula checks for
a reversed pair of outputs, using von Neumann order on the internal ordinals. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate LeStar_d / leStar_m (w f g) in M using I :=
  ⟪∃ k ∈ w, ∀ n ∈ w, ¬ n ∈ k → ∀ a ∈ w, ∀ b ∈ w, b ∈ a →
    ¬ (Formula.satisfies_orderedPairMem_iff(n,a,f) ∧ Formula.satisfies_orderedPairMem_iff(n,b,g))⟫

set_predicate Dominating_d / dominating_m (w D) in M using I :=
  ⟪(∀ f ∈ D, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) ∧
    ∀ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) → ∃ f ∈ D, leStar_sat_l(w,g,f)⟫

set_predicate Unbounded_d / unbounded_m (w D) in M using I :=
  ⟪(∀ f ∈ D, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) ∧
    ∀ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) → ∃ f ∈ D, ¬ leStar_sat_l(w,f,g)⟫

end

private theorem num_guard {n m : ℕ} (z : B) :
    (Name.mem (num n) (num m) ⇨ z) = ⨅ _ : ¬ m ≤ n, z := by
  by_cases h : m ≤ n
  · have a : Name.mem (num (B := B) n) (num m) = ⊥ :=
      bot_unique (le_of_points fun U hu =>
        ((not_lt_of_ge h) ((U.mem_num _ _).mp ((U.mem _ _).mpr hu))).elim)
    simp [a,h]
  · have a : Name.mem (num (B := B) n) (num m) = ⊤ :=
      top_unique (le_of_points fun U _ => (U.mem _ _).mp (U.lt_num (lt_of_not_ge h)))
    simp [a,h]

private theorem tail_guard {n k : ℕ} (z : B) :
    ((Name.mem (num n) (num k))ᶜ ⇨ z) = ⨅ _ : k ≤ n, z := by
  by_cases h : k ≤ n
  · have a : Name.mem (num (B := B) n) (num k) = ⊥ :=
      bot_unique (le_of_points fun U hu =>
        ((not_lt_of_ge h) ((U.mem_num _ _).mp ((U.mem _ _).mpr hu))).elim)
    simp [a,h]
  · have a : Name.mem (num (B := B) n) (num k) = ⊤ :=
      top_unique (le_of_points fun U _ => (U.mem _ _).mp (U.lt_num (lt_of_not_ge h)))
    simp [a,h]

theorem leStar_reads (f g : Name B) :
    Reads (leStar (rows f) (rows g)) (fun U =>
      LeStar_d U.pairs (U.proj naturals) (U.proj f) (U.proj g)) := by
  let bad (n a b : Name B) := Name.mem b a ⇨ (entry n a f ⊓ entry n b g)ᶜ
  let cmp (n : Name B) := ⨅ a : ℕ, ⨅ b : ℕ, bad n (num a) (num b)
  let tail (k : Name B) := ⨅ n : ℕ, (Name.mem (num n) k)ᶜ ⇨ cmp (num n)
  let R := fun (V : Point B) n a b => V.model.mem b a →
    ¬ (V.model.PairMember V.pairs n a (V.proj f) ∧ V.model.PairMember V.pairs n b (V.proj g))
  let C := fun (V : Point B) n => ∀ a, V.model.mem a (V.proj naturals) →
    ∀ b, V.model.mem b (V.proj naturals) → R V n a b
  have read (n : Name B) : Reads (cmp n) (fun U => C U (U.proj n)) :=
    Reads.allOf num (p := fun a => ⨅ b, bad n a (num b))
      (R := fun V a => ∀ b, V.model.mem b (V.proj naturals) → R V (V.proj n) a b) fun a =>
      Reads.allOf num (p := bad n a) (R := fun V b => R V (V.proj n) (V.proj a) b) fun b =>
        (Reads.mem b a).imp ((entry_reads n a f).conj (entry_reads n b g)).neg
  have e : leStar (rows f) (rows g) = ⨆ k, tail (num k) := by
    simp only [tail, cmp, bad, tail_guard, num_guard, leStar, relationValue, rows]
  rw [e]
  exact Reads.someOf num (p := tail)
    (R := fun V k => ∀ n, V.model.mem n (V.proj naturals) → ¬ V.model.mem n k → C V n) fun k =>
    Reads.allOf num (p := fun n => (Name.mem n k)ᶜ ⇨ cmp n)
      (R := fun V n => ¬ V.model.mem n (V.proj k) → C V n)
      fun n => (Reads.mem n k).neg.imp (read n)

end InfinitaryCombinatorics.Forcing.Boolean
