import Formalizations.UniversalNull.BitSplit
import Formalizations.UniversalNull.Coordinates

/-! One unused countably infinite row supplies complements before and after deleting any one track. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
local_alias "injN" => fun f => M.IsSetInjectionFromTo pairs f w w
local_alias "apart" => fun f g => ∀ i j k, Entry_d M i k f → ¬ Entry_d M j k g
variable (split : BitSplit_d pairs w h l)

theoremₛ complement_bits (main : injN h) (spare : injN r) (dis : apart h r) :
    ∃ l, BitSplit_d pairs w h l := by
  obtainₛ L,cut := ⟪k ∈ w | ¬ ∃ i, entry_sat_l(i,k,h)⟫
  have sub : M.MemberSubset L w := fun k hk => ((cut k).mp hk).1
  have card' : card w L := by
    refine ⟨r,⟨spare.1.1,spare.1.2.1,?_⟩,spare.2⟩
    intro j hj
    obtain_dep ⟨k,hk,jk⟩ := spare.1.2.2 _ hj
    exact ⟨k,(cut _).mpr ⟨hk,fun ⟨i,ik⟩ => dis i j k ik jk⟩,jk⟩
  obtain_dep ⟨l,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual zf pairs card' (CantorMass.inc Z sub)
  refine ⟨l,main,⟨⟨bij.1.1.1,bij.1.1.2.1,?_⟩,bij.1.2⟩,?_,?_⟩
  · intro j hj
    obtain_dep ⟨k,hk,jk⟩ := bij.1.1.2.2 j hj
    exact ⟨k,sub k hk,jk⟩
  · intro i j k ik jk
    exact ((cut k).mp (bij.1.1.output_mem_of_pairMember jk)).2 ⟨i,ik⟩
  intro k hk
  by_cases yes : ∃ i, ent i k h
  · exact .inl yes
  obtain_dep ⟨i,_,ik⟩ := bij.2 _ ((cut k).mpr ⟨hk,yes⟩)
  exact .inr ⟨i,ik⟩

include split in
theoremₛ factor_bits (other : injN m) (dis : apart h m) :
    ∃ K, injN K ∧ Composite_d M K l m := by
  obtainₛ K,fk,rule := ⟪i ∈ w ↦ j ∈ w | ∃ t, entry_sat_l(i,t,m) ∧ entry_sat_l(j,t,l)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨t,ht,it⟩ := other.1.2.2 _ hi
    rcases split.2.2.2 t ht with ⟨x,xt⟩ | ⟨j,jt⟩
    · exact (dis x i t xt it).elim
    exact ⟨j,t,it,jt⟩
  case unique =>
    rintro i _ j k ⟨x,ix,jx⟩ ⟨y,iy,ky⟩
    exact split.2.1.2 _ _ _ jx (other.1.1.2 _ _ _ iy ix ▸ ky)
  case bound =>
    rintro _ _ _ ⟨_,_,jt⟩
    exact split.2.1.1.input_mem_of_pairMember jt
  refine ⟨K,⟨fk,?_⟩,?_⟩
  · intro i j a ia ja
    obtain_dep ⟨_,x,ix,ax⟩ := (rule _ _).mp ia
    obtain_dep ⟨_,y,jy,ay⟩ := (rule _ _).mp ja
    exact other.2 _ _ _ ix (split.2.1.1.1.2 _ _ _ ay ax ▸ jy)
  intro i t
  constructor
  · intro it
    obtain_dep ⟨a,_,ia⟩ := fk.2.2 _ (other.1.input_mem_of_pairMember it)
    obtain_dep ⟨_,x,ix,ax⟩ := (rule _ _).mp ia
    exact ⟨a,ia,other.1.1.2 _ _ _ ix it ▸ ax⟩
  rintro ⟨a,ia,at'⟩
  obtain_dep ⟨_,x,ix,ax⟩ := (rule _ _).mp ia
  exact split.2.1.1.1.2 _ _ _ ax at' ▸ ix

include split in
theoremₛ reserve_bits (other : injN m) (spare : injN r)
    (dis : apart h m) (one : apart h r) (two : apart m r) :
    ∃ K a, BitSplit_d pairs w K a ∧ Composite_d M K l m := by
  obtain_dep ⟨K,fk,co⟩ := factor_bits Z split other dis
  obtain_dep ⟨R,fr,rem⟩ := factor_bits Z split spare one
  have distinct : apart K R := by
    intro i j k ik jk
    obtain_dep ⟨t,_,kt⟩ := split.2.1.1.2.2 _ (fk.1.output_mem_of_pairMember ik)
    exact two i j t ((co i t).mpr ⟨k,ik,kt⟩) ((rem j t).mpr ⟨k,jk,kt⟩)
  obtain_dep ⟨a,sub⟩ := complement_bits Z fk fr distinct
  exact ⟨K,a,sub,co⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
