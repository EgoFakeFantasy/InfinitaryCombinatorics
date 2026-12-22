import Formalizations.UniversalNull.MapCharge
import Formalizations.UniversalNull.PrescribedGeneric
import Formalizations.UniversalNull.ChargeAgreement

/-! Lift a prescribed generic through the given condition. Forced positivity then reflects exactly along a projection. -/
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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "atD" => extension_l M zf D V D
local_alias "atC" => extension_l M zf C S C
variable (sec : Section_d pairs C S D V f L)
local_alias "Ω₀" => projected M D V f Ξ
local_alias "smallExt" => atD (projected M D V f Ξ)
local_alias "largeExt" => atC Ξ
variable (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
open Samples Samples.Pricing
variable (nt : NamedCharge_d M w D V b A R z t) (tv : Nmap_d M L t v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "zC" => preserves_zfc_l oc Z
local_alias "valC" => Qval_d M C S C
local_alias "kint" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include od oc pr sec gen onto in
theoremₛ lift_projected_filter (pi : ent p i f) (gi : Ω i) :
    ∃ Ξ, Generic_d M C S C Ξ ∧ Ξ p ∧ projected M D V f Ξ = Ω := by
  have live : CompatibleWith M C S L Ω p := by
    refine ⟨pr.1.input_mem_of_pairMember pi,?_⟩
    intro j gj q jq
    obtain_dep ⟨k,gk,ki,kj⟩ := gen.directed i j gi gj
    obtain_dep ⟨r,hr,rp,rk⟩ := pr.2.2.2 _ _ pi _ (gen.proper _ gk).1 ki
    exact ⟨r,⟨hr,proper Z hr,rp⟩,(sec.2.2 _ _ _ _ rk jq).mpr kj⟩
  obtain_dep ⟨Ξ,gs,gp,same⟩ := prescribed_generic Z od oc (section_regular Z od pr sec) gen enum onto live
  refine ⟨Ξ,gs,gp,?_⟩
  rw [← section_pull Z od sec gs]
  funext j
  apply propext
  refine ⟨?_,fun gj => ?_⟩
  · rintro ⟨q,jq,gq⟩
    exact (same _ _ jq).mpr gq
  obtain_dep ⟨q,_,jq⟩ := sec.1.2.2 _ (gen.proper _ gj).1
  exact ⟨q,jq,(same _ _ jq).mp gj⟩

include hw od oc pr hb top sec hc high nt tv onto in
theoremₛ projection_hit (pi : ent p i f) :
    ChargeAt_d M C S c v x p ↔ ChargeAt_d M D V b t x i := by
  have hp := pr.1.input_mem_of_pairMember pi
  have hi := pr.1.output_mem_of_pairMember pi
  have nv := mapped_state Z hw od oc pr hb top sec hc high nt tv enum onto
  constructor
  · intro hit
    apply (must_hit Z od hb top enum onto nt.1 hi).mpr
    intro Ω gs gi e chk _ _ U vu
    obtain_dep ⟨Ξ,gg,gp,same⟩ := lift_projected_filter Z od oc pr gs sec enum onto pi gi
    obtain_dep ⟨j,cj,_,_⟩ := check_map_l oc zf gg (gg.upward _ _ gp hc (high _ hp))
    obtain_dep ⟨K,vk⟩ := name_value_l (R := S) (z := C) (U := Ξ) nv.1
    have got := ((mapped_state_value Z hw od oc pr hb top gg sec hc high nt tv j cj vk).2 x).mp
      ((charge_hit_truth Z oc gg hc j cj x vk).mp ⟨p,gp,hit⟩)
    rw [same] at got
    exact (charge_hit_truth Z od gs hb e chk x vu).mp got
  intro hit
  apply (must_hit Z oc hc high enum onto nv.1 hp).mpr
  intro Ξ gg gp j cj _ _ K vk
  exact ((mapped_state_value Z hw od oc pr hb top gg sec hc high nt tv j cj vk).2 x).mpr
    ⟨i,⟨hi,p,i,gp,pi,od.refl _ hi⟩,hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
