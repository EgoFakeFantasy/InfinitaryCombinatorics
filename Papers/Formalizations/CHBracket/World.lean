import Formalizations.CHBracket.Fine
import Mathlib.SetTheory.ZFC.Ordinal
import YesMetaZFC.SetTheory.Separation

/-!
# Transitive models for the embedding hypothesis

We use actual transitive sets in mathlib's universe of well-founded sets.
The formulas, schemata and satisfaction relation are those of YesMetaZFC.
We use collection and full separation and the choice-set axiom.
No theory here includes a large-cardinal assertion.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

abbrev Z := ZFSet.{0}

/-- The membership structure on a nonempty set. -/
def structureOn (u : Z) (inh : Nonempty ↥u) : Structure.{1} :=
  ⟨↥u,inh,fun x y => x.val ∈ y.val⟩

inductive Minus : Definitional.Project.Theory where
  | extensionality : Minus Axioms.extensionality
  | emptySet : Minus Axioms.emptySet
  | pairing : Minus Axioms.pairing
  | union : Minus Axioms.union
  | infinity : Minus Axioms.infinity
  | foundation : Minus Axioms.foundation
  | separation {n} (φ : UnarySchema n) : Minus (Axioms.Schema.separation φ)
  | collection {n} (φ : BinarySchema n) : Minus (Axioms.Schema.collection φ)
  | choice : Minus Axioms.choice

/-- A transitive set model of the indicated axioms. -/
structure World where
  U : Z
  transitive : U.IsTransitive
  inhabited : Nonempty ↥U
  theory : (structureOn U inhabited).Models Minus

namespace World

abbrev M (W : World) := structureOn W.U W.inhabited
variable {W : World} {n : ℕ}

theorem down {x y : Z} (hy : y ∈ W.U) (hx : x ∈ y) : x ∈ W.U :=
  W.transitive.subset_of_mem hy hx

def vals (ρ : Env W.M n) (i : Fin n) : Z := (ρ.bound i).val

theorem vals_push (ρ : Env W.M n) (z : W.M.Domain) :
    vals (ρ.push z) = Fin.cons z.val (vals ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

def env (ρ : Fin n → Z) (h : ∀ i, ρ i ∈ W.U) : Env W.M n :=
  ⟨fun i => ⟨ρ i,h i⟩,fun _ => W.inhabited.some⟩

theorem separation (W : World) : Sep_schema_d W.M := by
  intro n φ ρ A
  have sentence := W.theory.2 _ (.separation φ) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp
      sentence ρ.bound) A

end World

/-- Full elementarity, including all parameter assignments. -/
structure Elementary (W V : World) where
  j : Z → Z
  maps : ∀ {a}, a ∈ W.U → j a ∈ V.U
  transfer : ∀ {n : ℕ} (φ : Formula 1 n) (ρ : Env W.M n),
    Formula.satisfies ρ φ ↔ Formula.satisfies (ℳ := V.M)
      ⟨fun i => ⟨j (ρ.bound i).val,maps (ρ.bound i).property⟩,
       fun i => ⟨j (ρ.free i).val,maps (ρ.free i).property⟩⟩ φ

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
