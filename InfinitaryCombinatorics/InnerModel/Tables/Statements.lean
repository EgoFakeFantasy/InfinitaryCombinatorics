import InfinitaryCombinatorics.InnerModel.Tables.Product

/-! # Tsaban's finite-successor criterion and the cofinality of 𝔡

The obstruction to a uniform product law is provable in ZFC alone.
The positive implication uses the inclusion law, here supplied by
Dodd–Jensen covering.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate BoundCofLaw / boundCofLaw_m () in M using I :=
  ⟪∀ w N b d δ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isFunctionSpace_iff(N,w,w) →
    Formula.satisfies_isCardinal_iff(b) → Ev_b_d(w,N,b) →
    Formula.satisfies_isCardinal_iff(d) → Ev_d_d(w,N,d) →
    Formula.satisfies_isCofinality_iff(δ,d) → b ⊆ δ⟫

set_predicate Data / data_m (w N P d c) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isFunctionSpace_iff(N,w,w) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinal_iff(d) ∧
    Ev_d_d(w,N,d) ∧ Formula.satisfies_isCardinalOf_iff(c,P)⟫

set_predicate ProductLaw / productLaw_m () in M using I :=
  ⟪∀ w N P d c, Data(w,N,P,d,c) → Product(w,d,c)⟫

set_predicate GapLaw / gapLaw_m () in M using I :=
  ⟪∀ w N P d c, Data(w,N,P,d,c) → Gap(w,d,c)⟫

end

def boundCof : Sentence := ⟨boundCofLaw_m, boundCofLaw_m_freeClosed⟩

theoremₛ boundCof_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence boundCof ↔ BoundCofLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed boundCof f).symm.trans
    (boundCofLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

def tableProduct : Sentence := ⟨productLaw_m, productLaw_m_freeClosed⟩

theoremₛ product_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence tableProduct ↔ ProductLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed tableProduct f).symm.trans
    (productLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

def finiteGap : Sentence := ⟨gapLaw_m, gapLaw_m_freeClosed⟩

theoremₛ gap_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence finiteGap ↔ GapLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed finiteGap f).symm.trans
    (gapLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ boundCof_derives : Derives ZFC boundCof := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  apply (boundCof_iff_models (ZFC.models_zf_l C)).mpr
  intro w N b d δ hw sp cb hb _ hd cf
  exact bounding_le_cof C hw sp cb hb hd cf

theoremₛ product_gap_derives : Derives ZFC (implication tableProduct finiteGap) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, product_iff_models Z, gap_iff_models Z]
  intro h w N P d c data
  have prod := h w N P d c data
  obtain_dep ⟨hw, sp, _, cd, hd, cc⟩ := data
  exact gapOfProduct C hw sp cd hd cc.1 prod

theoremₛ inclusion_gap_product_derives :
    Derives ZFC (implication inclusion (implication finiteGap tableProduct)) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, implication_iff, inclusion_iff_models Z, product_iff_models Z, gap_iff_models Z]
  intro law h w N P d c data
  have gap := h w N P d c data
  obtain_dep ⟨hw, sp, _, cd, hd, _⟩ := data
  exact productOfGap C law hw sp cd hd gap

theoremₛ gap_product_derives :
    Derives noMeasurableTheory (implication finiteGap tableProduct) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_gap_product_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ product_failure_derives :
    Derives ZFC (implication (negated (implication finiteGap tableProduct)) innerMeasurable) :=
  lowerBound gap_product_derives

end InfinitaryCombinatorics.DoddJensen.Tables
