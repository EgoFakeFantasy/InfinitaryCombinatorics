import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Terminal
import InfinitaryCombinatorics.InnerModel.Lists.Regular
import InfinitaryCombinatorics.InnerModel.Lists.LocalFailure

/-! # Successor guessing from the absence of a measurable inner model

The singular argument uses the trace table and the measured successor.
The regular case uses the existing small lists. The meeting theorem is
then applied in the same model. No square hypothesis in K is required.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (I : kpair_convention_l.Interpretation M) in
set_predicate SuccessorWLaw / successorWLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(ν,w) → ν ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → ObjectW(w,ν,μ)⟫

def successorW : Sentence := ⟨successorWLaw_m,successorWLaw_m_freeClosed⟩

theoremₛ successorW_iff (Z : M.Models ZF) :
    M.SatisfiesSentence successorW ↔ SuccessorWLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed successorW f).symm.trans
    (successorWLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

theoremₛ singular_w (obstruction : TraceFailureLaw k)
    (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (sing : ∃ i, M.mem i χ ∧ M.IsCofinality I i χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w) :
    ObjectW I w ν μ := by
  apply Classical.byContradiction
  intro fail
  haveₛ⟨H,J,R,s,r,P,_,_,A,Δ,Q,loc,succ,sr,rm,fil,_,_,board,cd,_,_,hit⟩ :=
    obstruction w χ μ ν hw wc cc sing next one fail
  haveₛ⟨β,bd,_,cf,term,no⟩ := hit Δ cd
  exact term.impossible C hw wc cc next one cf (cd.1.1 β bd) succ sr rm fil
    loc.2.2.2.2.2 board no

theoremₛ successor_w (obstruction : TraceFailureLaw k) : SuccessorWLaw I := by
  intro w χ μ ν hw one nc cc next
  have wn := omega_one_gt C hw one
  have wc := cc.1.transitive _ nc _ wn
  by_cases reg : M.IsRegularCardinal I χ
  · exact w_of_lists C hw wc cc next one (regular_lists C hw wc reg next (one.1.transitive _ wn) nc)
  exact singular_w C obstruction hw wc cc (singular_of_irregular C hw wc cc reg).2 next one

theoremₛ successorW_derives : Derives noMeasurableTheory successorW := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  exact (successorW_iff z).mpr (successor_w c
    ((traceFailure_iff z).mp (FirstOrderSemantics.sound_l h traceFailure_derives)))

theoremₛ successorPr_derives : Derives noMeasurableTheory successorLocal := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  have weak := (successorW_iff z).mp (FirstOrderSemantics.sound_l h successorW_derives)
  have meet := (meeting_iff z).mp (FirstOrderSemantics.sound_l h meeting_derives)
  apply (successorLocal_iff z).mpr
  intro w χ μ ν hw one nc cc next
  have wc := cc.1.transitive _ nc _ (omega_one_gt c hw one)
  exact pr_of_w c hw wc cc next one (meet w ν χ hw one ⟨cc,wc⟩) (weak w χ μ ν hw one nc cc next)

theoremₛ successorW_lower_bound :
    Derives ZFC (implication (negated successorW) innerMeasurable) :=
  lowerBound successorW_derives

theoremₛ successorPr_lower_bound :
    Derives ZFC (implication (negated successorLocal) innerMeasurable) :=
  lowerBound successorPr_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
