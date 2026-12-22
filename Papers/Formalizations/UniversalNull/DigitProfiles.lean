import Formalizations.UniversalNull.DigitEndpoints
import Formalizations.UniversalNull.GridStrip

/-! At each mesh use one Boolean threshold for each position below the mesh. -/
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
variable (pf : Profile_d pairs w J f) (n : Mesh Z hw)

variable (M : Structure.{u}) in
set_predicate DigitLine_d / digitLine_m (J f n i a b g) in M :=
  ⟪∀ j r, entry_sat_l(j,r,g) ↔ j ∈ J ∧
    (exceeds_sat_l(f,n,j,i) ∧ Formula.satisfies_extensionalEq_iff_eq(r,b) ∨
     ¬ exceeds_sat_l(f,n,j,i) ∧ Formula.satisfies_extensionalEq_iff_eq(r,a))⟫

include Z in
theoremₛ digit_line (pa : M.mem a A) (pb : M.mem b A) (J f n i : M.Domain) :
    ∃ g, fn g J A ∧ DigitLine_d M J f n i a b g := by
  obtainₛ g,fg,read := ⟪j ∈ J ↦ r ∈ A |
    (exceeds_sat_l(f,n,j,i) ∧ r = b) ∨ (¬ exceeds_sat_l(f,n,j,i) ∧ r = a)⟫ using pairs
  case total =>
    intro j _
    by_cases h : Exceeds_d M f n j i
    · exact ⟨b,.inl ⟨h,rfl⟩⟩
    exact ⟨a,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro j _ r s (⟨h,rfl⟩|⟨h,rfl⟩) (⟨p,rfl⟩|⟨p,rfl⟩)
    · rfl
    · exact (p h).elim
    · exact (h p).elim
    · rfl
  case bound =>
    rintro j r _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact pb
    · exact pa
  exact ⟨g,fg,read⟩

include Z in
theoremₛ digit_profiles (ha : UnitReal_d pairs w a) (hb : UnitReal_d pairs w b)
    (J f n : M.Domain) :
    ∃ G, Profiles_d pairs w n J G ∧ ∀ i g, ent i g G → DigitLine_d M J f n i a b g := by
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ B,space' := ⟪J ⟶ A⟫ using pairs
  obtainₛ G,fg,read := ⟪i ∈ n ↦ g ∈ B | g ∈ B ∧ digitLine_sat_l(J,f,n,i,a,b,g)⟫ using pairs
  case total =>
    intro i _
    obtain_dep ⟨g,fg,read⟩ := digit_line Z ((space _).mpr ha.1) ((space _).mpr hb.1) J f n i
    exact ⟨g,(space' _).mpr fg,read⟩
  case unique =>
    rintro i _ g h ⟨hg,u⟩ ⟨hh,v⟩
    exact ((space' _).mp hg).1.1.eq_of_pairMember_iff Z.1 ((space' _).mp hh).1.1
      (fun j r => (u _ _).trans (v _ _).symm)
  refine ⟨G,?_,fun _ _ ig => ((read _ _).mp ig).2.2⟩
  intro i hi
  obtain_dep ⟨g,hg,ig⟩ := fg.2.2 _ hi
  refine ⟨g,ig,?_,fun _ ih => fg.1.2 _ _ _ ih ig⟩
  intro j hj
  have fun' := (space' _).mp hg
  obtain_dep ⟨r,_,jr⟩ := fun'.2.2 _ hj
  refine ⟨r,jr,?_,fun _ js => fun'.1.2 _ _ _ js jr⟩
  rcases ((((read _ _).mp ig).2.2 j r).mp jr).2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hb
  exact ha

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
