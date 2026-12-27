import Formalizations.MeetingMADNegativeInner.DyadicFSigma

/-! Exact object-language consequence of the fixed dyadic model:
every infinite MAD's generated ideal is contained in an actual proper
nonprincipal Fσ ideal on ω. This is the negation of the Laflamme
property, with no appeal to exterior topology or an assumed model. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeNoLaflammeMad_d / nativeNoLaflammeMad_m () bound in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ ∀ A, madFamily_sat_l(w,A) →
    ∃ J, Id_ideal_d(w,J) ∧ Id_nonprincipal_d(w,J) ∧ nativeCantorFSigma_sat_l(w,J) ∧
      ∀ X, Mad.idealSmall_sat_l(w,A,X) → X ∈ J⟫

noncomputable def noLaflammeMadSentence : Sentence :=
  ⟨nativeNoLaflammeMad_m,nativeNoLaflammeMad_m_freeClosed⟩

variable {w K W h A : M.Domain}

/-- A literal Katetov reduction gives an actual admissible Fσ ideal
containing every actual finite-error finite-union member of the MAD
ideal. This is valid in arbitrary ZFC models. -/
theorem dyadic_reduction_no_laflamme (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (red : DyadicReduction_d pairs w K W A h) :
    ∃ J, Id_ideal_d w J ∧ Id_nonprincipal_d w J ∧ NativeCantorFSigma_d pairs w J ∧
      ∀ X, Mad.IdealSmall_d pairs w A X → M.mem X J := by
  obtainₛ J,hJ := ⟪X ∈ 𝒫(w) | dyadicPreimageSmall_sat_l(w,K,W,h,X)⟫ using pairs
  have law X : M.mem X J ↔ M.MemberSubset X w ∧ DyadicPreimageSmall_d pairs w K W h X := hJ X
  have base : Id_base_d w J := by
    refine ⟨fun X xJ => ((law X).mp xJ).1,?_,?_,?_⟩
    · obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
      exact ⟨o,empty,(law o).mpr ⟨fun x hx => (empty x hx).elim,dyadic_preimage_small_empty Z hw empty⟩⟩
    · intro X Y xJ YX
      obtain ⟨sub,small⟩ := (law X).mp xJ
      exact (law Y).mpr ⟨fun p py => sub p (YX p py),dyadic_preimage_small_down Z small YX⟩
    · intro X Y xJ yJ
      obtain ⟨xw,xs⟩ := (law X).mp xJ
      obtain ⟨yw,ys⟩ := (law Y).mp yJ
      obtain_dep ⟨V,hV⟩ := KP.exists_unionOfTwo kp X Y
      exact ⟨V,(law V).mpr ⟨fun p hp => ((hV p).mp hp).elim (xw p) (yw p),
        dyadic_preimage_small_union Z hw grid hV xs ys⟩,hV⟩
  have proper : Id_proper_d w J := by
    intro h
    obtain ⟨_,Y,pre,small⟩ := (law w).mp h
    have eq : Y = W := Z.1.eq_of_same_members Y W (fun p => ⟨fun hp => ((pre p).mp hp).1,
      fun pw => by obtain ⟨a,aw,pa⟩ := red.1.2.2 p pw; exact (pre p).mpr ⟨pw,a,aw,pa⟩⟩)
    exact dyadic_grid_not_small Z hw grid (eq ▸ small)
  have nonprincipal : Id_nonprincipal_d w J := by
    intro a aw
    obtainₛ S,hS := ⟪{a}⟫
    obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
    have sub : M.MemberSubset S w := fun p hp => ((hS p).mp hp).symm ▸ aw
    have ideal : Mad.IdealSmall_d pairs w A S :=
      ⟨sub,o,fun p hp => (empty p hp).elim,ZF.finite_empty_l pairs zf hw empty,a,aw,
        fun p hp ap => (KP.mem_irrefl_d kp a (((hS p).mp hp) ▸ ap)).elim⟩
    exact ⟨S,(law S).mpr ⟨sub,red.2 S ideal⟩,hS⟩
  exact ⟨J,⟨base,proper⟩,nonprincipal,pullback_fsigma Z hw grid red.1 law,
    fun X small => (law X).mpr ⟨small.1,red.2 X small⟩⟩

theorem no_laflamme_sentence_iff : M.SatisfiesSentence noLaflammeMadSentence ↔
    ∃ w, M.IsOmega w ∧ ∀ A, MadFamily_d pairs w A →
      ∃ J, Id_ideal_d w J ∧ Id_nonprincipal_d w J ∧ NativeCantorFSigma_d pairs w J ∧
        ∀ X, Mad.IdealSmall_d pairs w A X → M.mem X J := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro H
    let f := fun _ : FreeVarId => Classical.choice M.nonempty
    exact (nativeNoLaflammeMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mp (H f)
  · intro H f
    exact (nativeNoLaflammeMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr H

include Z in
theorem fixed_dyadic_implies_no_laflamme (h : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence noLaflammeMadSentence := by
  obtain ⟨w,K,W,hw,grid,all⟩ := (fixed_dyadic_sentence_iff Z).mp h
  apply (no_laflamme_sentence_iff Z).mpr
  refine ⟨w,hw,fun A ha => ?_⟩
  obtain ⟨h,red⟩ := all A ha
  exact dyadic_reduction_no_laflamme Z hw grid red

include Z in
/-- The actual consistency receiver for the exact requested negative
Laflamme assertion and the sufficient literal no-inner-measurable
assertion. No generic or final model is assumed to exist by this theorem;
the other construction modules must supply it. -/
theorem no_laflamme_joint_consistency_of_dyadic_model
    (h : M.SatisfiesSentence fixedDyadicAllMadSentence)
    (hl : M.SatisfiesSentence noTransitiveZfcInLSentence) :
    Consistent (fun s => ZFC s ∨ s = noLaflammeMadSentence ∨ s = noTransitiveZfcInLSentence) :=
  joint_consistency_of_model Z noLaflammeMadSentence (fixed_dyadic_implies_no_laflamme Z h) hl

end Formalizations.MeetingMADNegativeInner
