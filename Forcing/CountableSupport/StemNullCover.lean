import StemCentered
import ChainResult

/-! The σ-centered prefix theorem and its application to the covering number of the null ideal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open Definable

section
variable (θ : UnarySchema 2)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Initial_d / initial_m () bound in M using J :=
  ⟪∀ w P δ b F K α D V, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → Formula.satisfies_cardinalLessOrEqual_iff(α,P) →
    binary_pred_anchor_l[history θ false] (rowₛ[δ,b,w],F,K,w) →
    entry_sat_l(α,D,F) → entry_sat_l(α,V,K) → sigma_sat_l(w,D,V)⟫

noncomputable def initial : Sentence := ⟨initial_m θ,initial_m_freeClosed θ⟩
end

variable {φ ψ : BinarySchema 1}

/-- Internally, every prefix of cardinality at most the ground continuum
has a dense σ-centered subset. The ordinal indexing the prefix can have
arbitrary cofinality. -/
theoremₛ derives_initial (spec : Ordered.{0} (Stem.formula φ ψ)) (free : Stem.FreeSide.{0} φ) :
    Derives ZFC (initial (Stem.formula φ ψ)) := by
  apply Values.derive_on_countable_grounds
  intro G z enum onto η
  apply (initial_sat_l _ (pairing z) z.1 η).mpr
  intro w P δ b F K α D V hw power size hist hd hv
  exact sigma_stems z enum onto spec free hw power size
    ((history_iff z _ false w δ b F K).mp hist) hd hv

/-- The terminal iteration need not itself be σ-centered. Every proper
initial stage satisfies the size hypothesis, and each new real has a
bounded prefix name. -/
theoremₛ stem_cover (spec : IsCCC.{u} (Stem.formula φ ψ)) (free : Stem.FreeSide.{u} φ) :
    Result.{u} (Stem.formula φ ψ) coverOne false := by
  intro G z enum onto w κ γ P δ b F K D V ch it hd hv U gen η
  have st := it.1.stages γ D V hd hv
  have pr := ccc_proper_l st.order z ch.1 (chain z _ spec ch.1 it γ D V hd hv)
  refine small_cover z ch it.1 it.2.1 hd hv pr ?_ gen η
  intro α ha B R hb hr
  obtain ⟨hw,_,two,power,bijection⟩ := ch
  obtain_dep ⟨f,hf⟩ := (two.2 α (two.1.mem ha)).mp ha
  obtain_dep ⟨j,hj⟩ := bijection.2
  exact sigma_stems z enum onto spec.toOrdered free hw power
    (ZF.exists_compositionInjection (ZFC.models_zf_l z) (pairing z) hf hj.1) it hb hr

theoremₛ hechler_cover : Result.{u} Hechler.formula coverOne false :=
  stem_cover Hechler.chain Stem.natStem_free

theoremₛ ed_cover : Result.{u} EventuallyDifferent.formula coverOne false :=
  stem_cover EventuallyDifferent.chain Stem.natStem_free

theoremₛ anti_cover : Result.{u} AntiLocalization.formula coverOne false :=
  stem_cover AntiLocalization.chain Stem.antiStem_free

theoremₛ derives_hechler : Derives ZFC (initial Hechler.formula) :=
  derives_initial Hechler.ordered Stem.natStem_free

theoremₛ derives_ed : Derives ZFC (initial EventuallyDifferent.formula) :=
  derives_initial EventuallyDifferent.ordered Stem.natStem_free

theoremₛ derives_anti : Derives ZFC (initial AntiLocalization.formula) :=
  derives_initial AntiLocalization.ordered Stem.antiStem_free

end Centered
end InfinitaryCombinatorics.CountableSupport
