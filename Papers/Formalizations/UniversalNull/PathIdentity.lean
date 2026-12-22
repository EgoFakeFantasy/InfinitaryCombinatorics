import Formalizations.UniversalNull.PathMap
import Formalizations.UniversalNull.FaUnit

/-! Reflexive path inequalities and the state-preserving identity on every marked interval. -/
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
open BooleanZF Compression Insertion Support
variable {A' B' T' H' V' D' Q' C' U' S' b' c' R' X' Y' z' f' g' h' I' : M.Domain}
open Forest Samples
variable (alg : Cba_d pairs H T z) (left : Old_d pairs H T z Q)
    (mid : Old_d pairs H T z A) (sub : M.MemberSubset Q A)
    (big : Cba_d pairs H' T' z') (left' : Old_d pairs H' T' z' Q')
    (mid' : Old_d pairs H' T' z' A') (sub' : M.MemberSubset Q' A')
    (hom : Cbh_d pairs H T z H' T' z' F)
    (inj : ∀ x y t, ent x t F → ent y t F → x = y)

include hw alg left mid in
theoremₛ path_identity (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (id : ∀ x y, ent x y F ↔ M.mem x H ∧ y = x) :
    PathMap_d pairs w T z Q A T z Q A F := by
  intro D V b C S c f D' V' b' C' S' c' f' one other
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := order_pair_unique Z alg left mid one other
  obtain_dep ⟨L,p,l,lo⟩ := identity_section Z D V
  obtain_dep ⟨I,r,i,hi⟩ := identity_section Z C S
  have od := part_order Z alg left.1 one.1.1
  have oc := part_order Z alg mid.1 one.2.1.1
  have hb := one.1.2.2.1
  have top := one.1.2.2.2
  have hc := one.2.1.2.2.1
  have high := one.2.1.2.2.2
  have pr := one.2.2.1
  have face : LimitFace_d pairs D V b C S f D V C S f L I := by
    refine ⟨od,oc,pr,hb,top,⟨L,p,l⟩,⟨I,r,i⟩,?_⟩
    intro x y a d xy xa yd
    obtain rfl := ((hi _ _).mp xy).2
    exact (lo _ _).mpr ⟨pr.1.output_mem_of_pairMember xa,pr.1.1.2 _ _ _ yd xa⟩
  have comp : Composite_d M I f f := by
    intro x y
    constructor
    · exact fun xy => ⟨x,(hi _ _).mpr ⟨pr.1.input_mem_of_pairMember xy,rfl⟩,xy⟩
    rintro ⟨a,xa,ay⟩
    exact ((hi _ _).mp xa).2 ▸ ay
  have paid := fa_reflect Z hw oc oc r hc high enum onto (by
    intro x y a d xa yd ad
    rw [((hi _ _).mp xa).2,((hi _ _).mp yd).2] at ad
    exact ad)
  refine ⟨L,I,?_,?_,face,lift_square Z hw od oc pr hb top oc r pr comp i hc high
    enum onto lo paid⟩
  · intro x y
    exact (lo x y).trans ⟨fun v => ⟨v.1,(id _ _).mpr ⟨left.1 _ ((one.1.1.1 _).mp v.1).1,v.2⟩⟩,
      fun v => ⟨v.1,((id _ _).mp v.2).2⟩⟩
  intro x y
  exact (hi x y).trans ⟨fun v => ⟨v.1,(id _ _).mpr ⟨mid.1 _ ((one.2.1.1.1 _).mp v.1).1,v.2⟩⟩,
    fun v => ⟨v.1,((id _ _).mp v.2).2⟩⟩

include hw alg left in
theoremₛ prices_reflexive (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    PricesOver_d pairs w T z Q Q := by
  intro D V b C S c f one
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z one.1 one.2.1 (closed_algebra Z alg left)
  obtain_dep ⟨I,sec,id⟩ := one.2.2.2
  have od := part_order Z alg left.1 one.1.1
  apply fa_reflect Z hw od od one.2.2.1 one.1.2.2.1 one.1.2.2.2 enum onto
  intro x y a d xa yd ad
  have eq t j (tj : ent t j f) : j = t :=
    one.2.2.1.1.1.2 _ _ _ tj (sec.2.1 _ _
      ((id _ _).mpr ⟨one.2.2.1.1.input_mem_of_pairMember tj,rfl⟩))
  rwa [eq _ _ xa,eq _ _ yd] at ad

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
