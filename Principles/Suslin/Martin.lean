import Branch
import Extension
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Object-theoretic MA ⇒ SH and the forcing side of independence. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u

open YesMetaZFC.SetTheory.InnerModel

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Martin's axiom for families of at most ℵ₁ dense sets. -/
set_predicate MA1_d / ma1_m[𝒞] () bound in M using I :=
  ⟪∃ ω κ η, Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ, ω) ∧
    Formula.satisfies_isCardinalSuccessor_iff(η, κ) ∧ ma_sat_l(ω, η)⟫

end

noncomputable def maImpliesSH : Sentence :=
  ⟨.imp (ma1_m kpair_convention_l) (sh_m kpair_convention_l), by
    simp only [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]
    exact ⟨ma1_m_freeClosed kpair_convention_l, sh_m_freeClosed kpair_convention_l⟩⟩

theorem sh_of_ma {M : Structure.{u}} (C : M.Models ZFC) (ma : HasMA M C) :
    M.SatisfiesSentence sh := by
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
  obtain_dep ⟨ω, κ, η, hw, hk, hs, hm⟩ := ma
  intro f
  exact (sh_sat_l I C.1 (⟨Fin.elim0, f⟩ : Env M 0)).mpr
    ⟨ω, κ, hw, hk, fun _ _ _ T cc => ma_branch C hw hk hs hm T cc⟩

theorem ma_implies_sh : Derives ZFC maImpliesSH := by
  apply FirstOrderSemantics.complete_l
    (YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom ⟨Axioms.extensionality, .zf .extensionality, rfl⟩)
  intro M C f
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  apply (Formula.satisfies_imp_iff ρ (ma1_m kpair_convention_l) (sh_m kpair_convention_l)).mpr
  exact fun h => sh_of_ma C ((ma1_sat_l I C.1 ρ).mp h) f

/-- No model-existence hypothesis is added to the object theory. -/
theorem sh_model : ∃ M : Structure.{1}, M.Models ZFC_SH := by
  obtain_dep ⟨M, C, ma⟩ := ma_model
  refine ⟨M, C.1, fun s hs => ?_⟩
  rcases hs with hz | rfl
  · exact C.2 s hz
  · exact sh_of_ma C ma

theorem sh_consistent : Consistent ZFC_SH := by
  obtain ⟨M, h⟩ := sh_model
  exact FirstOrderSemantics.consistent_l h

theorem not_derives_negSH : ¬ Derives ZFC negSH := by
  intro proof
  obtain ⟨M, h⟩ := sh_model
  obtain ⟨a⟩ := M.nonempty
  have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
  have no := FirstOrderSemantics.sound_l C proof
  exact (Formula.satisfies_neg_iff (⟨Fin.elim0, fun _ => a⟩ : Env M 0) _).mp
    (no (fun _ => a)) (h.2 sh (Or.inr rfl) (fun _ => a))

end InfinitaryCombinatorics.Suslin
