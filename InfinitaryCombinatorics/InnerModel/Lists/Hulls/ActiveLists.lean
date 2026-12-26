import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PullClub

/-! # Exact club lists from a single iterable carrier

This theorem takes the common chart carrier explicitly. The ambient
anti-large-cardinal hypothesis enters only at the later dichotomy.
此处明列承载全部图表的可迭代结构，反大基数假设只在后续二分中使用。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate ActiveListLaw / activeListLaw_m () in M using p,p.1,I :=
  ⟪∀ w χ μ H J R, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) →
    RegionCharts(χ,μ,H,J,R) → (∃ X U, Dj_iterable_d(μ,X,U) ∧ H ⊆ X) →
    ∀ ν, w ∈ ν → ListLaw(χ,μ,ν)⟫

end

def activeLists : Sentence := ⟨activeListLaw_m,activeListLaw_m_freeClosed⟩

theoremₛ activeLists_iff (Z : M.Models ZF) :
    M.SatisfiesSentence activeLists ↔ ActiveListLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed activeLists f).symm.trans
    (activeListLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ active_lists (C : M.Models ZFC) : ActiveListLaw (ZF.modelsKP (ZFC.models_zf_l C)) := by
  intro w χ μ H J R hw wc cc next rows data ν wn
  haveₛ⟨Γ,Q,board⟩ := exact_board C hw wc cc next rows data
  let z := ZFC.models_zf_l C
  let i := kp_pair_l (ZF.modelsKP z)
  have inf : M.IsInfiniteCardinal i w χ :=
    ⟨cc,ZF.exists_inclusionInjection z i (cc.1.transitive _ wc)⟩
  exact board.lists C hw cc.1 (ZFC.hartogs_regular_l i C hw inf next) wn

theoremₛ activeLists_derives : Derives ZFC activeLists := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  exact (activeLists_iff (ZFC.models_zf_l h)).mpr (active_lists h)

end InfinitaryCombinatorics.DoddJensen.Guessing
