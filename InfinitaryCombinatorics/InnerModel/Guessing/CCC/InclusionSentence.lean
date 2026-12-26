import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Inclusion
import YesMetaZFC.Model.Forcing.CCC.Syntax
import YesMetaZFC.Model.Forcing.Reflection.Criterion

/-! # Every positive condition forces the covering formula

Countable countermodels are used internally by the forcing criterion.
The two derivations quantify over all internal ccc orders. The one
for countable widths needs only the corresponding ground sentence.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M) (θ : Sentence)

set_predicate Chain / chain_m (w B R z) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ ccc_sat_l(w,B,R,z)⟫

private theoremₛ sentence_closed (s : Sentence) : s.formula.FreeClosed := s.freeClosed

attribute [local simp] sentence_closed in
set_predicate ForcesCover / forcesCover_m () in M
    using I, (0 : Nat), (θ.formula), (θ.freeClosed) :=
  ⟪∀ w B R z, Chain(w,B,R,z) → cond_order_sat_l(B,R,z) →
    ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
      force_at_anchor_sat_l(rowₛ[] ,B,R,z,p,B)⟫

end

def forcesCover (θ : Sentence) : Sentence := ⟨forcesCover_m θ,forcesCover_m_freeClosed θ⟩

abbrev forcesInclusion : Sentence := forcesCover inclusion
abbrev forcesCountable : Sentence := forcesCover countableFormula

theoremₛ forcesCover_iff (Z : M.Models ZF) (θ : Sentence) :
    M.SatisfiesSentence (forcesCover θ) ↔ ForcesCover (kp_pair_l (ZF.modelsKP Z)) θ := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed (forcesCover θ) f).symm.trans
    (forcesCover_sat_l (kp_pair_l (ZF.modelsKP Z)) θ Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ forces_cover (θ : Sentence) (C : M.Models ZFC) (law : M.SatisfiesSentence θ)
    (stable : ∀ (N : Structure.{u}) (A : N.Models ZFC) (w B R z p : N.Domain) (U : N.Domain → Prop),
      N.SatisfiesSentence θ → N.IsOmega w →
      Ccc_d N (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l A))) w B R z →
      Cond_order_d N B R z → Generic_d N B R z U → U p →
      (extension_l N (ZFC.models_zf_l A) B R z U).SatisfiesSentence θ) :
    ForcesCover (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ := by
  intro w B R z chain order p pb ne
  let Z := ZFC.models_zf_l C
  let Γ : Definitional.Project.Theory := fun s => ZFC s ∨ s = θ
  have models : M.Models Γ := by
    refine ⟨Z.1,?_⟩
    rintro s (hs | rfl)
    · exact C.2 s hs
    exact law
  let ρ : Env M 5 := ⟨fun i => [w,B,R,z,p].get i,fun _ => B⟩
  let α : Formula 1 5 := chain_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : α.FreeClosed := chain_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have raw : Formula.satisfies ρ α :=
    (chain_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr chain
  have force := forces_of_countable_generics_l (Γ := Γ) θ.formula θ.freeClosed
    α closed Fin.elim0 (.bound 1) (.bound 2) (.bound 3) (.bound 4) (fun i => Fin.elim0 i)
    rfl rfl rfl rfl (by
      intro N Z' h _ η O _ _ _ data U g hp ξ _
      have A : N.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
      have ac := (chain_sat_l (kp_pair_l (ZF.modelsKP Z')) Z'.1 η
        (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp data
      have valid := stable N A _ _ _ _ _ U (h.2 _ (.inr rfl)) ac.1 ac.2 O g hp
      exact (Formula.closed_env_l θ.formula θ.freeClosed (ρ := ⟨Fin.elim0,ξ.free⟩) (η := ξ)
        (funext fun i => Fin.elim0 i)).mp ((readClosed θ ξ.free).mpr valid))
    Z models ρ order (fun i => Fin.elim0 i) pb ne raw
  exact (forces_env_l Z.1 θ.formula θ.freeClosed _ _ (fun i => Fin.elim0 i) p).mp force

theoremₛ inclusion_preservation_derives : Derives ZFC (implication inclusion forcesInclusion) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  intro h
  apply (forcesCover_iff (ZFC.models_zf_l C) inclusion).mpr
  apply forces_cover inclusion C h
  intro N A w B R z p U law hw hc O g hp
  exact (inclusion_iff_models (ZFC.models_zf_l (preserves_zfc_l O A g))).mpr
    (preserve_inclusion O A g hw hc hp ((inclusion_iff_models (ZFC.models_zf_l A)).mp law))

theoremₛ countable_preservation_derives :
    Derives ZFC (implication countableFormula forcesCountable) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  intro h
  apply (forcesCover_iff (ZFC.models_zf_l C) countableFormula).mpr
  apply forces_cover countableFormula C h
  intro N A w B R z p U law hw hc O g hp
  exact (countable_iff (ZFC.models_zf_l (preserves_zfc_l O A g))).mpr
    (preserve_countable O A g hw hc hp ((countable_iff (ZFC.models_zf_l A)).mp law))

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
