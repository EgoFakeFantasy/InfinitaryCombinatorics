import DefinableFactor

/-! A single semantic interface for the poset in a generic extension.
All properties concern the ordinary three-variable definition. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Definable

/-- The order, carrier and top are uniquely defined in every ZFC model.
No forcing assertions and no facts about earlier stages are inputs. -/
structure Description (φ : UnarySchema 2) : Prop where
  exists_triple : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 0,
    ∃ T A t, Formula.satisfies (((η.push T).push A).push t) φ.code.erase
  unique : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η η' : Env N 3,
    Formula.satisfies η φ.code.erase → Formula.satisfies η' φ.code.erase →
    η.bound 2 = η'.bound 2 ∧ η.bound 1 = η'.bound 1 ∧ η.bound 0 = η'.bound 0

structure Presentation (φ : UnarySchema 2) extends Description.{u} φ where
  valid : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
    Formula.satisfies η φ.code.erase →
    Preord_d N (η.bound 1) (η.bound 2) ∧
    Top_d (M := N) (η.bound 1) (η.bound 2) (η.bound 0) ∧
    Proper_exists_d (kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C))))
      (η.bound 1) (η.bound 2)

variable {φ : UnarySchema 2}

theorem Description.defines (h : Description.{u} φ) : Defines.{u} φ := by
  constructor
  · intro N C η
    simpa only [schema_eval, relation, carrier, Formula.satisfies_exists_iff] using
      h.exists_triple N C η
  · intro N C η T S ht hs
    simp only [schema_eval, relation, carrier, Formula.satisfies_exists_iff] at ht hs
    obtain ⟨A, t, a⟩ := ht
    obtain ⟨B, s, b⟩ := hs
    exact (h.unique N C _ _ a b).1
  · intro N C η A B ha hb
    simp only [schema_eval, carrier, Formula.satisfies_exists_iff] at ha hb
    obtain ⟨t, a⟩ := ha
    obtain ⟨s, b⟩ := hb
    exact (h.unique N C _ _ a b).2.1
  · intro N C η a b ha hb
    simp only [schema_eval] at ha hb
    exact (h.unique N C _ _ ha hb).2.2

theorem Presentation.projections (h : Presentation.{u} φ) : IsProper.{u} φ := by
  refine ⟨⟨h.toDescription.defines, fun N C η hη =>
    ⟨(h.valid N C η hη).1, (h.valid N C η hη).2.1⟩⟩, ?_⟩
  intro N C η hη
  obtain ⟨t, hφ⟩ := (Formula.satisfies_exists_iff η φ.code.erase).mp hη
  exact (h.valid N C (η.push t) hφ).2.2

/-- The input poset has no parameters. Each stage recomputes its
definition in the extension rather than checking the ground carrier. -/
theorem Presentation.iteration (h : Presentation.{u} φ) {ω γ cf} (hw : M.IsOmega ω)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧
      (∀ α B R, Entry_d M α B F → Entry_d M α R G → Proper_d pairs ω B R B) ∧
      ∀ U, Generic_d M D V D U → Reads Z ω γ F G b D V U :=
  iterate Z hw hc large (factor Z φ h.projections (nilEnv ω))

end Definable

end InfinitaryCombinatorics.CountableSupport
