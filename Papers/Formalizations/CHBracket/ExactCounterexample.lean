import Formalizations.CHBracket.MissingClass
import Formalizations.CHBracket.IterationResult

/-!
# The measurable countermodel, including the entire missed class

All four statements concern functions on unordered pairs. The
implications about finite and countable spectra are derived in ZF.
ZFC is used for the reverse CH implication and the binary threshold.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

open Cubical

theorem excludes_spectrum (zf : M.Models ZF) (h : M.SatisfiesSentence missingClass) :
    ¬ M.SatisfiesSentence strong := by
  let J := canonical zf
  obtain ⟨w,k,c,E,hw,hk,hc,s,d,_,_,g⟩ :=
    (missingClass_sat_l J zf.1 _).mp ((at_env _ M.nonempty.some).mp h)
  intro t
  obtain ⟨v,l,b,hv,hl,hb,D,r,F,f,hit⟩ :=
    (strong_sat_l J zf.1 _).mp ((at_env _ M.nonempty.some).mp t)
  obtain rfl := Structure.IsOmega.eq_l zf.1 hw hv
  obtain rfl := first_unique _ zf hk hl
  obtain rfl := next_unique _ zf hc hb
  obtain rfl := zf.1.eq_of_same_members E D (fun u => (s u).trans (r u).symm)
  obtain ⟨A,sub,eq,_,_,avoid⟩ := g F f
  obtain ⟨q,_,hq⟩ := hw.1.1
  obtain ⟨n,hn,_,no⟩ := avoid q hq
  exact no (hit A sub eq n hn)

theorem class_imp_negative : Derives ZF (implies missingClass (negate strong)) := by
  apply LargeModels.complete .extensionality
  intro L z
  rw [implication_at,neg_iff L.nonempty.some]
  exact excludes_spectrum z

theorem reverse_ch : Derives ZFC (implies strong nativeNotCH) := by
  apply LargeModels.complete (.zf .extensionality)
  intro L z
  have m := ZFC.models_zf_l z
  rw [implication_at,strong_at m,← native_notCH_at m]
  exact (implication_at _ _).mp (FirstOrderSemantics.sound_l z strong_imp_notCH)

theorem threshold : Derives ZFC (iffSentence binary nativeNotCH) := by
  apply LargeModels.complete (.zf .extensionality)
  intro L z
  have m := ZFC.models_zf_l z
  rw [iff_at,binary_at m,Object.binary_at z,native_notCH_at m]

abbrev countertheory : YesMetaZFC.SetTheory.Theory :=
  add missingClass (add binary (add finite (add (negate strong) (add continuumTwo ZFC))))

theorem counter_of_model (model : ∃ L : Structure.{1}, Setting L ∧ L.SatisfiesSentence twoColors ∧
    ¬ L.SatisfiesSentence Object.strong) : Consistent countertheory := by
  obtain ⟨L,m,thin,_⟩ := model
  have z := ZFC.models_zf_l m.zfc
  have f := (finite_at z).mpr thin
  have g := misses_at z f
  have p := (binary_at z).mpr ((Object.binary_at m.zfc).mpr m.larger)
  have n := (neg_iff L.nonempty.some _).mpr (excludes_spectrum z g)
  exact FirstOrderSemantics.consistent_l (insert_model (insert_model (insert_model (insert_model
    (insert_model m.zfc m.cont) n) f) p) g)

theorem counterexample {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent countertheory := counter_of_model (thin_model h.some.hasHulls)

variable {κ : Cardinal.{0}} {A : Type} [CompleteBooleanAlgebra A]

theorem iteration_class (h : IterationConclusion κ A) : sentence A missingClass = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  have z := ZFC.models_zf_l U.models_zfc
  obtain ⟨w,P,bg,thin,_⟩ := (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mp
    (U.mono U.top h.2.1.symm.le)
  apply misses_at z
  apply (finite_at z).mpr
  exact (at_env _ U.model.nonempty.some).mpr ((finiteTheorem_sat_l U.pairs U.extensional _).mpr
    ⟨w,_,_,bg.1,bg.2.1,bg.2.2.1,thin⟩)

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
