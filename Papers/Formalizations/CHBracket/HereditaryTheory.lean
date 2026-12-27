import Formalizations.CHBracket.HereditarySets

/-!
# The transitive class used for reflection

The axiom list is exactly the one in the embedding hypothesis.
Its collection scheme follows from choosing one witness per element
in the metatheory, with no bound on the ranks of the choices.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} (l : ℵ₀ ≤ κ)
include l

theorem infinity :
    ∃ w : Node κ, (∃ e, (∀ z, ¬ E z e) ∧ E e w) ∧
      ∀ x, E x w → ∃ s, (∀ z, E z s ↔ E z x ∨ z = x) ∧ E s w := by
  let w := Ordinal.omega0.{0}.toZFSet
  have small : Light κ w := light_ord l (by simpa using l)
  refine ⟨⟨w,small⟩,⟨⟨∅,light_empty l⟩,fun _ => ZFSet.notMem_empty _,?_⟩,?_⟩
  · change (∅ : Z) ∈ w
    rw [← Ordinal.toZFSet_zero,Ordinal.toZFSet_mem_toZFSet_iff]
    exact Ordinal.omega0_pos
  intro x hx
  obtain ⟨α,ha,eq⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
  have a : (insert x.val x.val : Z) ∈ w := by
    rw [← eq,← Ordinal.toZFSet_add_one,Ordinal.toZFSet_mem_toZFSet_iff]
    simpa using Ordinal.natCast_lt_omega0 (n+1)
  refine ⟨⟨_,small.down a⟩,fun z => ZFSet.mem_insert_iff.trans ?_,a⟩
  exact (or_congr Subtype.val_inj Iff.rfl).trans or_comm

attribute [local simp] Formula.satisfies_mem_iff Formula.satisfies_neg_iff
  Formula.satisfies_conj_iff Formula.satisfies_disj_iff Formula.satisfies_imp_iff
  Formula.satisfies_iff_iff Formula.satisfies_forall_iff Formula.satisfies_exists_iff
  Formula.satisfies_subset_iff

theorem theory : (ambient l).Models Minus := by
  have a := extensional l
  refine ⟨a,fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_extensionalEq_iff_eq a]
    exact (ext (κ := κ))
  | emptySet =>
    simp only [Axioms.emptySet,Sentence.ofFormula,Formula.satisfies_exists_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    exact ⟨⟨∅,light_empty l⟩,fun _ => ZFSet.notMem_empty _⟩
  | pairing =>
    simp [Axioms.pairing,Sentence.ofFormula,Formula.satisfies_extensionalEq_iff_eq a]
    exact two l
  | union =>
    simp [Axioms.union,Sentence.ofFormula]
    exact union l
  | infinity =>
    simp [Axioms.infinity,Sentence.ofFormula,Formula.satisfies_extensionalEq_iff_eq a]
    exact infinity l
  | foundation =>
    simp [Axioms.foundation,Sentence.ofFormula]
    exact fun x y h => regularity x ⟨y,h⟩
  | choice =>
    simp [Axioms.choice,Sentence.ofFormula,Formula.extensionalNe,
      Formula.satisfies_extensionalEq_iff_eq a]
    intro x h p
    obtain ⟨c,hc⟩ := select l x h
      (fun i hi j hj ne ⟨z,zi,zj⟩ => p i hi j hj ne z zi zj)
    refine ⟨c,fun y hy => ?_⟩
    obtain ⟨b,m,t⟩ := hc y hy
    exact ⟨b,m,fun d hd h' => t d ⟨hd,h'⟩⟩
  | separation p =>
    apply (Formula.satisfies_forallClosure_iff _ _).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d ⟨b,f⟩ p).mpr
      (fun x => cut l x (p.denote ⟨b,f⟩))
  | collection p =>
    apply (Formula.satisfies_forallClosure_iff _ _).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d ⟨b,f⟩ p).mpr
      (fun x => collect_relation l x (p.denote ⟨b,f⟩))

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
