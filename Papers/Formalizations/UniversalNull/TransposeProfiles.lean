import Formalizations.UniversalNull.GridTranspose

/-! The transposed family is a set in the model, even for arbitrary voter spaces. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)

include p in
theoremₛ transpose_profiles :
    ∃ H, Profiles_d pairs w J I H ∧ Transposed_d M I J G H := by
  obtainₛ A,pa := ⟪w ⟶ w⟫ using pairs
  obtainₛ B,pb := ⟪I ⟶ A⟫ using pairs
  obtainₛ H,fh,rh := ⟪j ∈ J ↦ g ∈ B | g ∈ B ∧ ∀ i r,
    entry_sat_l(i,r,g) ↔ i ∈ I ∧ ∃ f, entry_sat_l(i,f,G) ∧ entry_sat_l(j,r,f)⟫ using pairs
  case total =>
    intro j hj
    obtainₛ g,fg,rg := ⟪i ∈ I ↦ r ∈ A | ∃ f, entry_sat_l(i,f,G) ∧ entry_sat_l(j,r,f)⟫ using pairs
    case total =>
      intro i hi
      exact ⟨_,_,row_entry Z p hi,voter_entry Z (row_profile Z p hi) hj⟩
    case unique =>
      rintro i hi r s ⟨f,if',jr⟩ ⟨g,ig,js⟩
      have ef := (p i hi).choose_spec.2.2 _ if'
      have eg := (p i hi).choose_spec.2.2 _ ig
      subst f g
      have unique := (row_profile Z p hi j hj).choose_spec.2.2
      exact (unique r jr).trans (unique s js).symm
    case bound =>
      rintro i r hi ⟨f,if',jr⟩
      have ef := (p i hi).choose_spec.2.2 _ if'
      subst f
      have eq := (row_profile Z p hi j hj).choose_spec.2.2 _ jr
      exact (pa r).mpr (eq.symm ▸ (voter_real Z (row_profile Z p hi) hj).1)
    exact ⟨g,(pb _).mpr fg,rg⟩
  case unique =>
    rintro j hj f g ⟨hf,rf⟩ ⟨hg,rg⟩
    exact ((pb _).mp hf).1.1.eq_of_pairMember_iff Z.1 ((pb _).mp hg).1.1
      (fun i r => (rf _ _).trans (rg _ _).symm)
  have axis : Transposed_d M I J G H := by
    intro i hi j hj f g r fi jg
    have read := ((rh _ _).mp jg).2.2
    refine ⟨fun jr => (read _ _).mpr ⟨hi,f,fi,jr⟩,?_⟩
    intro ir
    obtain_dep ⟨_,t,it,jr⟩ := (read _ _).mp ir
    have e := ((p i hi).choose_spec.2.2 t it).trans ((p i hi).choose_spec.2.2 f fi).symm
    exact e ▸ jr
  refine ⟨H,?_,axis⟩
  intro j hj
  obtain_dep ⟨g,hg,jg⟩ := fh.2.2 j hj
  refine ⟨g,jg,?_,fun _ jx => fh.1.2 _ _ _ jx jg⟩
  intro i hi
  have pr := row_profile Z p hi
  have ig := (axis i hi j hj _ _ _ (row_entry Z p hi) jg).mp (voter_entry Z pr hj)
  exact ⟨_,ig,voter_real Z pr hj,fun _ ir => ((pb _).mp hg).1.2 _ _ _ ir ig⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
