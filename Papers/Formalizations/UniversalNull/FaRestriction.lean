import Formalizations.UniversalNull.FaExtension
import Formalizations.UniversalNull.PriceRestriction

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include od oc pr in
theoremₛ order_price_down (price : OrderPrice_d pairs w C S) :
    OrderPrice_d pairs w D V := by
  obtain_dep ⟨A,R,z,f₀,ro,big,pf⟩ := price
  obtain_dep ⟨U,⟨B,T,L,reg,alg,emb⟩,_,_⟩ := complete_coordinate Z oc od pr ro big
  obtain_dep ⟨g,pg,_⟩ := restrict_price Z alg.toBoolean_d big.toBoolean_d
    emb.1.toBh_d emb.2.2.1 pf
  exact ⟨B,T,z,g,reg,alg,pg⟩

include od oc pr hb top in
theoremₛ fa_shrink (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U R U) (pg : Projection_d pairs U R C S g)
    (ph : Projection_d pairs U R D V h) (comp : Composite_d M g f h)
    (fa : Fa_d pairs w D V b U R h) : Fa_d pairs w D V b C S f := by
  apply force_paid Z od oc pr hb top enum onto
  intro Ω gen e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨Q',R',dst,oq,large,price⟩ :=
    (pays_iff Z od ou ph hb top enum onto).mpr fa _ gen e chk inj full _ trace
  obtain_dep ⟨P',src⟩ := quotient_domain Z ez e inj full trace C f
  obtain_dep ⟨S',small,op⟩ := quotient_order Z ez e inj full src oc
  obtain_dep ⟨_,_,F,pf,_⟩ := quotient_projection Z od gen e inj full src op pg comp dst oq
  exact ⟨P',S',src,op,small,order_price_down ez small large pf price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
