import Countermodel

/-! Opposite models and both non-derivability results in the same Project kernel. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


noncomputable def diamondImpliesNegSH : Sentence :=
  ⟨.imp diamond_m (.neg (sh_m kpair_convention_l)), by
    simp only [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]
    exact ⟨diamond_m_freeClosed, sh_m_freeClosed kpair_convention_l⟩⟩

theorem diamond_implies_negSH : Derives ZFC diamondImpliesNegSH := by
  apply FirstOrderSemantics.complete_l
    (YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom ⟨Axioms.extensionality, .zf .extensionality, rfl⟩)
  intro M C f
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  apply (Formula.satisfies_imp_iff ρ diamond_m (.neg (sh_m kpair_convention_l))).mpr
  intro h
  exact negSH_of_diamond C (fun g =>
    (diamond_sat (ZFC.models_zf_l C) (⟨Fin.elim0, g⟩ : Env M 0)).mpr
      ((diamond_sat (ZFC.models_zf_l C) ρ).mp h)) f

theorem constructible_negSH : Derives ZFL negSH := by
  apply FirstOrderSemantics.complete_l
    (YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom ⟨Axioms.extensionality, .zf .extensionality, rfl⟩)
  intro M h
  have z : M.Models ZF := ⟨h.1, fun s hs => h.2 s (.zf hs)⟩
  exact negSH_of_diamond (js_zfc_l z (h.2 _ .constructible)) (diamond_zfl h)

noncomputable def ZFC_negSH : YesMetaZFC.SetTheory.Theory := fun s => ZFC s ∨ s = negSH

theorem constructible_model {M : Structure.{u}} (z : M.Models ZF) :
    (l_model_l (ZF.models_kpi_l z)).Models ZFC_negSH := by
  have c := l_model_zfc_l z
  refine ⟨c.1, fun s hs => ?_⟩
  rcases hs with hs | rfl
  · exact c.2 s hs
  · exact negSH_of_diamond c (diamond_in_L z)

/-- The same countable ground yields the L model and the forcing model. -/
theorem opposite_models {M : Structure.{u}} (z : M.Models ZF)
    (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ N : Structure.{u}, N.Models ZFC_SH ∧
      (l_model_l (ZF.models_kpi_l z)).Models ZFC_negSH := by
  obtain_dep ⟨N, c, ma⟩ := ma_from_countable z e he
  refine ⟨N, ⟨c.1, fun s hs => ?_⟩, constructible_model z⟩
  rcases hs with hs | rfl
  · exact c.2 s hs
  · exact sh_of_ma c ma

theorem negSH_model : ∃ M : Structure.{1}, M.Models ZFC_negSH := by
  obtain_dep ⟨M, c, _⟩ := countable_ground_l
  exact ⟨_, constructible_model (ZFC.models_zf_l c)⟩

theorem sh_consistency : Consistent ZFC_SH ∧ Consistent ZFC_negSH := by
  obtain ⟨M, h⟩ := negSH_model
  exact ⟨sh_consistent, FirstOrderSemantics.consistent_l h⟩

theorem sh_independent : (¬ Derives ZFC sh) ∧ (¬ Derives ZFC negSH) := by
  refine ⟨fun proof => ?_, not_derives_negSH⟩
  obtain ⟨M, h⟩ := negSH_model
  obtain ⟨a⟩ := M.nonempty
  have c : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
  exact (Formula.satisfies_neg_iff (⟨Fin.elim0, fun _ => a⟩ : Env M 0) _).mp
    (h.2 negSH (Or.inr rfl) (fun _ => a)) (FirstOrderSemantics.sound_l c proof (fun _ => a))

end InfinitaryCombinatorics.Suslin
