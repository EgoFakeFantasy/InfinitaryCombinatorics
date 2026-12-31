import Formalizations.CHBracket.ThreeColors
import Formalizations.CHBracket.TwoModel
import Formalizations.CHBracket.Independence

/-!
# Derivations and independence of the finite partition relation

The finite assertion implies failure of the full spectrum in ZF.
The positive forcing thus refutes the finite assertion too. The two
Boolean models have the same prescribed value of the continuum.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

def implies (p q : Sentence) : Sentence :=
  ⟨.imp p.formula q.formula,p.freeClosed,q.freeClosed⟩

theorem implication_at {M : Structure.{1}} (p q : Sentence) :
    M.SatisfiesSentence (implies p q) ↔
    (M.SatisfiesSentence p → M.SatisfiesSentence q) := by
  rw [at_env _ M.nonempty.some,at_env p M.nonempty.some,at_env q M.nonempty.some]
  exact Formula.satisfies_imp_iff _ _ _

private theorem derive {T : YesMetaZFC.SetTheory.Theory} {p q : Sentence}
    (base : ∀ {s}, ZF s → T s)
    (f : ∀ {M : Structure.{1}}, M.Models ZF → M.SatisfiesSentence p → ¬ M.SatisfiesSentence q) :
    Derives T (implies p (negate q)) := by
  apply LargeModels.complete (base .extensionality)
  intro M m
  rw [implication_at,neg_iff M.nonempty.some]
  exact f ⟨m.1,fun _ h => m.2 _ (base h)⟩

theorem finite_forbids {M : Structure.{1}} (m : M.Models ZF)
    (p : M.SatisfiesSentence twoColors) : ¬ M.SatisfiesSentence strong := by
  intro q
  let a := M.nonempty.some
  exact finite_excludes_strong m ((finiteTheorem_sat_l (canonical m) m.1 _).mp
    ((at_env _ a).mp p)) ((strong_sat_l (canonical m) m.1 _).mp ((at_env _ a).mp q))

theorem finite_imp_zf : Derives ZF (implies twoColors (negate strong)) :=
  derive (fun h => h) finite_forbids

theorem finite_imp : Derives ZFC (implies twoColors (negate strong)) :=
  derive ZFC.Axiom.zf finite_forbids

theorem continuum_imp : Derives ZF (implies continuumTwo notCH) := by
  apply derive (fun h => h)
  intro M m p q
  let a := M.nonempty.some
  exact continuum_ne_ch (canonical m) m ((continuumTwo_sat_l (canonical m) m.1 _).mp
    ((at_env _ a).mp p)) ((ch_sat_l (canonical m) m.1 _).mp ((at_env _ a).mp q))

theorem reverse_exclusion : Derives ZF (implies strong (negate twoColors)) := by
  apply derive (fun h => h)
  exact fun m p q => finite_forbids m q p

theorem finite_unprovable : ¬ Derives (add continuumTwo ZFC) twoColors := by
  obtain ⟨M,m,yes⟩ := yes_model
  exact fun d => finite_forbids (ZFC.models_zf_l m.zfc)
    (FirstOrderSemantics.sound_l (insert_model m.zfc m.cont) d) yes

open Cubical
variable {κ : Cardinal.{0}}

theorem finite_splits (h : HasHulls κ) :
    Splits (add continuumTwo ZFC) twoColors ∧ Splits (add notCH ZFC) twoColors ∧
    Splits ZFC twoColors := by
  obtain ⟨M,m,thin,_⟩ := thin_model h
  obtain ⟨N,n,yes⟩ := yes_model
  have no := fun a => finite_forbids (ZFC.models_zf_l n.zfc) a yes
  exact ⟨split_of_models (insert_model m.zfc m.cont) (insert_model n.zfc n.cont) thin no,
    split_of_models (insert_model m.zfc m.larger) (insert_model n.zfc n.larger) thin no,
    split_of_models m.zfc n.zfc thin no⟩

theorem measurable_finite_splits (h : IsMeasurable κ) :
    Splits (add continuumTwo ZFC) twoColors ∧ Splits (add notCH ZFC) twoColors ∧
    Splits ZFC twoColors := finite_splits h.some.hasHulls

theorem ramsey_finite_splits (h : IsStronglyRamsey κ) :
    Splits (add continuumTwo ZFC) twoColors ∧ Splits (add notCH ZFC) twoColors ∧
    Splits ZFC twoColors := finite_splits h.hasHulls

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
