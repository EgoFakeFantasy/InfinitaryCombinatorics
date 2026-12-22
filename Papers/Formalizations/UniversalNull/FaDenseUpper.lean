import Formalizations.UniversalNull.LiveRestriction
import Formalizations.UniversalNull.FaRestriction

/-! A dense map over a fixed base induces a dense map on each generic quotient. The strictly positive state condition therefore passes in both directions. -/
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
open Forest Insertion Samples Samples.Pricing
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (oa : Cond_order_d M A R A) (pg : Projection_d pairs A R D V g)
    (map : Dmap_d C S C A R A h) (fh : fn h C A)
    (comp : Composite_d M h g f)

include Z pr comp in
theoremₛ presented_live {B : Type u} (e : M.Domain → B) (Ω : M.Domain → Prop) (v : B) :
    (∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = v) ↔
    ∃ p x, ent p x h ∧ Accepted M g Ω x ∧ e p = v := by
  constructor
  · rintro ⟨p,_,⟨i,pi,gi⟩,eq⟩
    obtain_dep ⟨x,px,xi⟩ := (comp _ _).mp pi
    exact ⟨p,x,px,⟨i,xi,gi⟩,eq⟩
  rintro ⟨p,x,px,⟨i,xi,gi⟩,eq⟩
  have pi := (comp _ _).mpr ⟨x,px,xi⟩
  exact ⟨p,pr.1.input_mem_of_pairMember pi,⟨i,pi,gi⟩,eq⟩

include od oc pr hb top oa pg map fh comp in
theoremₛ fa_dense_upper (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Fa_d pairs w D V b C S f ↔ Fa_d pairs w D V b A R g := by
  rw [← pays_iff Z od oc pr hb top enum onto,← pays_iff Z od oa pg hb top enum onto]
  constructor
  · intro pay Ω gs e chk inj full Γ trace
    have ez := preserves_zfc_l od Z gs
    obtain_dep ⟨P',S',src,op,small,price⟩ := pay _ gs e chk inj full _ trace
    obtain_dep ⟨Q',dst⟩ := quotient_domain Z ez e inj full trace A g
    obtain_dep ⟨R',big,oq⟩ := quotient_order Z ez e inj full dst oa
    have raw v := (src v).trans (presented_live Z pr comp e Ω v)
    obtain_dep ⟨G,dm,_⟩ := live_restriction Z ez e inj full oa oc pg gs map raw dst op oq fh
    exact ⟨Q',R',dst,oq,big,(price_by_dense ez small big dm).mp price⟩
  intro pay Ω gs e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gs
  obtain_dep ⟨Q',R',dst,oq,big,price⟩ := pay _ gs e chk inj full _ trace
  obtain_dep ⟨P',src⟩ := quotient_domain Z ez e inj full trace C f
  obtain_dep ⟨S',small,op⟩ := quotient_order Z ez e inj full src oc
  have raw v := (src v).trans (presented_live Z pr comp e Ω v)
  obtain_dep ⟨G,dm,_⟩ := live_restriction Z ez e inj full oa oc pg gs map raw dst op oq fh
  exact ⟨P',S',src,op,small,(price_by_dense ez small big dm).mpr price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
