import YesMetaZFC.SetTheory.GeneralizedContinuum
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Aleph.Recursion
import Formalizations.CHBracket.Compress
import Formalizations.CHBracket.World
import Formalizations.CHBracket.Independence

/-!
# Agreement with YesMetaZFC's Hartogs formulation of CH

The comparison of the two sentences uses ZF alone. The Hartogs bound
makes the power set well orderable, so Cantor gives the exact size.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {M : Structure.{1}}

theorem native_ch_iff (I : kpair_convention_l.Interpretation M) (zf : M.Models ZF) :
    CH_d I ↔ YesMetaZFC.SetTheory.CH_d I := by
  constructor
  · rintro ⟨w,k,P,hw,hk,hp,e⟩
    obtain ⟨f,hf⟩ := e.symm zf I
    exact ⟨w,P,k,hw,hp,ZF.hartogs_bound_l I zf hk.1.1 hk.2.2 hk.2.1,f,hf.1⟩
  rintro ⟨w,P,k,hw,hp,hk,l⟩
  have h : M.IsHartogsNumber I k w := hk
  refine ⟨w,k,P,hw,⟨h.isCardinal zf I,?_,fun i hi => (h.2 i (h.1.mem hi)).mp hi⟩,
    hp,(ZF.hartogs_power_eq_l I zf hp h l).symm zf I⟩
  exact fun a => KP.mem_irrefl_d (ZF.modelsKP zf) _ ((h.2 k h.1).mpr a)

abbrev nativeCH : Sentence := ch_sentence_l kpair_convention_l
abbrev nativeNotCH : Sentence := not_ch_sentence_l kpair_convention_l

theorem native_ch_at (zf : M.Models ZF) :
    M.SatisfiesSentence ch ↔ M.SatisfiesSentence nativeCH := by
  let I := canonical zf
  rw [at_env _ M.nonempty.some,at_env nativeCH M.nonempty.some]
  exact (ch_sat_l I zf.1 _).trans ((native_ch_iff I zf).trans
    (YesMetaZFC.SetTheory.ch_sat_l I zf.1 _).symm)

theorem native_notCH_at (zf : M.Models ZF) :
    M.SatisfiesSentence notCH ↔ M.SatisfiesSentence nativeNotCH := by
  change M.SatisfiesSentence (negate ch) ↔ M.SatisfiesSentence (negate nativeCH)
  rw [neg_iff M.nonempty.some,neg_iff M.nonempty.some,native_ch_at zf]

def iffSentence (p q : Sentence) : Sentence :=
  ⟨.iff p.formula q.formula,p.freeClosed,q.freeClosed⟩

theorem iff_at (p q : Sentence) :
    M.SatisfiesSentence (iffSentence p q) ↔
    (M.SatisfiesSentence p ↔ M.SatisfiesSentence q) := by
  rw [at_env _ M.nonempty.some,at_env p M.nonempty.some,at_env q M.nonempty.some]
  exact Formula.satisfies_iff_iff _ _ _

theorem native_ch_zf : Derives ZF (iffSentence ch nativeCH) := by
  apply LargeModels.complete .extensionality
  exact fun _ zf => (iff_at _ _).mpr (native_ch_at zf)

theorem native_notCH_zf : Derives ZF (iffSentence notCH nativeNotCH) := by
  apply LargeModels.complete .extensionality
  exact fun _ zf => (iff_at _ _).mpr (native_notCH_at zf)

theorem Setting.native (s : Setting M) : M.Models (ZFC_not_CH kpair_convention_l) := by
  refine ⟨s.zfc.1,?_⟩
  rintro t (h|rfl)
  · exact s.zfc.2 _ h
  exact (native_notCH_at (ZFC.models_zf_l s.zfc)).mp s.larger

theorem native_split_models (neg : ∃ N : Structure.{1}, Setting N ∧ ¬ N.SatisfiesSentence strong) :
    Splits (ZFC_not_CH kpair_convention_l) strong := by
  obtain ⟨N,n,no⟩ := neg
  obtain ⟨A,a,yes⟩ := yes_model
  exact split_of_models a.native n.native yes no

theorem native_notCH_splits {κ : Cardinal.{0}} (h : Cubical.IsMeasurable κ) :
    Splits (ZFC_not_CH kpair_convention_l) strong := native_split_models (no_model h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
