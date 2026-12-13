import Independence
import LineToTree
import TreeToLine

/-! Equivalence of the two closed sentences, and independence for lines. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


noncomputable def treeIffLine : Sentence :=
  ⟨.iff (sh_m kpair_convention_l) (lineSH_m kpair_convention_l), by
    simp only [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]
    exact ⟨sh_m_freeClosed kpair_convention_l, lineSH_m_freeClosed kpair_convention_l⟩⟩

noncomputable def negLineSH : Sentence :=
  ⟨.neg (lineSH_m kpair_convention_l), by
    simp only [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]
    exact lineSH_m_freeClosed kpair_convention_l⟩

noncomputable def ZFC_lineSH : YesMetaZFC.SetTheory.Theory := fun s => ZFC s ∨ s = lineSH
noncomputable def ZFC_negLineSH : YesMetaZFC.SetTheory.Theory := fun s => ZFC s ∨ s = negLineSH

theorem tree_iff_line : Derives ZFC treeIffLine := by
  apply FirstOrderSemantics.complete_l
    (YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom ⟨Axioms.extensionality, .zf .extensionality, rfl⟩)
  intro M C f
  let I := kpair_interpretation_l M C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  apply (Formula.satisfies_iff_iff ρ (sh_m kpair_convention_l) (lineSH_m kpair_convention_l)).mpr
  exact (sh_sat_l I C.1 ρ).trans ((show SH_d I ↔ LineSH I from
    ⟨lineSH_of_SH C, SH_of_lineSH C⟩).trans (lineSH_sat_l I C.1 ρ).symm)

theorem transfer_line {M : Structure.{u}} (h : M.Models ZFC_SH) : M.Models ZFC_lineSH := by
  have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
  refine ⟨C.1, fun s hs => ?_⟩
  rcases hs with hz | rfl
  · exact C.2 s hz
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  exact ((Formula.satisfies_iff_iff ρ (sh_m kpair_convention_l) (lineSH_m kpair_convention_l)).mp
    (FirstOrderSemantics.sound_l C tree_iff_line f)).mp (h.2 sh (Or.inr rfl) f)

theorem transfer_negLine {M : Structure.{u}} (h : M.Models ZFC_negSH) : M.Models ZFC_negLineSH := by
  have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
  refine ⟨C.1, fun s hs => ?_⟩
  rcases hs with hz | rfl
  · exact C.2 s hz
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0, f⟩
  apply (Formula.satisfies_neg_iff ρ (lineSH_m kpair_convention_l)).mpr
  intro line
  exact (Formula.satisfies_neg_iff ρ (sh_m kpair_convention_l)).mp
    (h.2 negSH (Or.inr rfl) f)
    (((Formula.satisfies_iff_iff ρ (sh_m kpair_convention_l) (lineSH_m kpair_convention_l)).mp
      (FirstOrderSemantics.sound_l C tree_iff_line f)).mpr line)

theorem opposite_line_models {M : Structure.{u}} (z : M.Models ZF)
    (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ N : Structure.{u}, N.Models ZFC_lineSH ∧
      (YesMetaZFC.SetTheory.InnerModel.l_model_l (ZF.models_kpi_l z)).Models ZFC_negLineSH := by
  obtain_dep ⟨N, positive, negative⟩ := opposite_models z e he
  exact ⟨N, transfer_line positive, transfer_negLine negative⟩

theorem line_consistency : Consistent ZFC_lineSH ∧ Consistent ZFC_negLineSH := by
  obtain ⟨M, h⟩ := sh_model
  obtain ⟨N, g⟩ := negSH_model
  exact ⟨FirstOrderSemantics.consistent_l (transfer_line h),
    FirstOrderSemantics.consistent_l (transfer_negLine g)⟩

theorem line_independent : (¬ Derives ZFC lineSH) ∧ (¬ Derives ZFC negLineSH) := by
  constructor
  · intro proof
    obtain ⟨M, h⟩ := negSH_model
    obtain ⟨a⟩ := M.nonempty
    have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
    exact (Formula.satisfies_neg_iff (⟨Fin.elim0, fun _ => a⟩ : Env M 0) _).mp
      ((transfer_negLine h).2 negLineSH (Or.inr rfl) (fun _ => a))
      (FirstOrderSemantics.sound_l C proof (fun _ => a))
  · intro proof
    obtain ⟨M, h⟩ := sh_model
    obtain ⟨a⟩ := M.nonempty
    have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
    exact (Formula.satisfies_neg_iff (⟨Fin.elim0, fun _ => a⟩ : Env M 0) _).mp
      (FirstOrderSemantics.sound_l C proof (fun _ => a))
      ((transfer_line h).2 lineSH (Or.inr rfl) (fun _ => a))

end InfinitaryCombinatorics.Suslin
