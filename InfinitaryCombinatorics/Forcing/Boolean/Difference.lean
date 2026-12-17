import InfinitaryCombinatorics.Forcing.Boolean.Relational
import InfinitaryCombinatorics.Forcing.SmallProper

/-! The relational invariant for eventual difference on Baire space.
The two sides quantify over all internal functions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal
section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Different_d / different_m (w f g) in M using I :=
  ⟪¬ ∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ ∃ a ∈ w,
    Formula.satisfies_orderedPairMem_iff(n,a,f) ∧ Formula.satisfies_orderedPairMem_iff(n,a,g)⟫

set_predicate BelowDiffDom_d / belowDiffDom_m (w μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) →
    ∃ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) ∧ ∀ y ∈ A, ¬ different_sat_l(w,x,y)⟫

set_predicate BelowDiffBound_d / belowDiffBound_m (w μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) →
    (∀ x ∈ A, Formula.satisfies_isFunctionFromTo_iff(x,w,w)) →
    ∃ y, Formula.satisfies_isFunctionFromTo_iff(y,w,w) ∧ ∀ x ∈ A, ¬ ¬ different_sat_l(w,x,y)⟫

set_predicate DiffDom_d / diffDom_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ y ∈ A, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) ∧
      ∀ x, Formula.satisfies_isFunctionFromTo_iff(x,w,w) → ∃ y ∈ A, different_sat_l(w,x,y)) ∧
    ∀ μ ∈ κ, belowDiffDom_sat_l(w,μ)⟫

set_predicate DiffBound_d / diffBound_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧
      (∀ x ∈ A, Formula.satisfies_isFunctionFromTo_iff(x,w,w)) ∧
      ∀ y, Formula.satisfies_isFunctionFromTo_iff(y,w,w) → ∃ x ∈ A, ¬ different_sat_l(w,x,y)) ∧
    ∀ μ ∈ κ, belowDiffBound_sat_l(w,μ)⟫
end

theorem different_reads (f g : Name B) :
    Reads (tailValue different (rows f) (rows g))
      (fun V => Different_d V.pairs (V.proj naturals) (V.proj f) (V.proj g)) := by
  let p (n : Name B) := ⨆ a : ℕ, entry n (num a) f ⊓ entry n (num a) g
  let R := fun (V : Point B) n => ∃ a, V.model.mem a (V.proj naturals) ∧
    V.model.PairMember V.pairs n a (V.proj f) ∧ V.model.PairMember V.pairs n a (V.proj g)
  have read (n : Name B) : Reads (p n) (fun V => R V (V.proj n)) :=
    Reads.someOf num (p := fun a => entry n a f ⊓ entry n a g)
      (R := fun V a => V.model.PairMember V.pairs (V.proj n) a (V.proj f) ∧
        V.model.PairMember V.pairs (V.proj n) a (V.proj g))
      (fun a => (entry_reads n a f).conj (entry_reads n a g))
  have e : tailValue different (rows f) (rows g) =
      (infiniteValue fun n => p (num n))ᶜ := by
    simp [tailValue,different,infiniteValue,p,compl_iInf,compl_iSup,rows]
  rw [e]
  exact (read_often (p := p) (R := R) read).neg

def diffCode : RelationCode (baireCode (B := B)) baireCode (tailValue different) where
  rel V := Different_d V.pairs (V.proj naturals)
  event x y := tailValue different (rows x) (rows y)
  read := different_reads
  eval x y _ _ := by simp only [baireCode,rows_graph]

theorem Point.difference_at (U : Point B) {κ μ : Cardinal} (h : TailPair B different κ μ) :
    DiffBound_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) ∧
    DiffDom_d U.pairs (U.proj naturals) (U.proj (ordName μ.ord)) := by
  constructor
  · apply diffCode.bounding U h.1 (p := fun a =>
      value (args naturals a) (belowDiffBound_m (.bound 0) (.bound 1)))
    intro a V
    rw [← V.truth,belowDiffBound_sat_l V.pairs V.extensional]
    rfl
  · apply diffCode.minimum U h.2 (p := fun a =>
      value (args naturals a) (belowDiffDom_m (.bound 0) (.bound 1)))
    intro a V
    rw [← V.truth,belowDiffDom_sat_l V.pairs V.extensional]
    rfl

end InfinitaryCombinatorics.Forcing.Boolean
