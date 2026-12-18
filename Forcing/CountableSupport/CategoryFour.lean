import CategoryLaws
import CategoryModels
import MadBlockModels

/-! All four minima for category in each of the two finite support models. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open Definable

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Four_d / four_m () bound in M using I :=
  ⟪∃ w k c P S N, Values.baseValues_sat_l(w,k,c,P) ∧ spectrum_sat_l(w,S,N,k,c,c,c)⟫

noncomputable def four : Sentence := ⟨four_m,four_m_freeClosed⟩
noncomputable def combined := joint Stem.tightModel four

include Z in
theoremₛ full_values (η : Env M 0)
    (left : Formula.satisfies η Stem.tightModel.formula)
    (right : Formula.satisfies η categoryTwo.formula) :
    Formula.satisfies η four.formula := by
  obtain_dep ⟨w,k,c,P,base,_,_,_,_,bn,dn,_⟩ := (Stem.tightModel_sat_l pairs Z.1 η).mp left
  obtain_dep ⟨v,j,d,Q,S,N,prev,space,cov,unif⟩ := (categoryTwo_sat_l pairs Z.1 η).mp right
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base prev
  exact (four_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,space,
    add_one Z base.1 space base.2.1 bn,cov,unif,
    cof_continuum Z base.1 space base.2.2.2.1 base.2.2.2.2 dn⟩

theoremₛ combine {θ : UnarySchema 2} (old : Result.{u} θ Stem.tightModel false)
    (cat : Result.{u} θ categoryTwo false) : Result.{u} θ combined false := by
  apply (old.jointly cat).map
  intro N z η sat
  obtain ⟨left,right⟩ := (joint_iff η Stem.tightModel categoryTwo).mp sat
  exact (joint_iff η Stem.tightModel four).mpr ⟨left,full_values z η left right⟩

theoremₛ ed_four : Result.{u} EventuallyDifferent.formula combined false :=
  combine Stem.ed_tight ed_category

theoremₛ anti_four : Result.{u} AntiLocalization.formula combined false :=
  combine Stem.anti_tight anti_category

include Z in
theoremₛ read_two (η : Env M 0) (sat : Formula.satisfies η four.formula) :
    Formula.satisfies η categoryTwo.formula := by
  obtain_dep ⟨w,k,c,P,S,N,base,space,_,cv,non,_⟩ := (four_sat_l pairs Z.1 η).mp sat
  exact (categoryTwo_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,space,cv,non⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
