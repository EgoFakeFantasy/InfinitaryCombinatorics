import Formalizations.UniversalNull.LocalOrder
import Formalizations.UniversalNull.PreparationEscape
import Formalizations.UniversalNull.SampleExtension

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (alg : BooleanZF.Cba_d pairs A T z) (map : TaggedTop_d pairs d V A T z Φ)
    (within : ∀ p q, M.mem p d → ent p q V → M.mem q d)
open Samples
variable (tr : Trials_d pairs w J I L)
    (panel : Panel_d pairs A T z J F) (pos : Samples.Positive_d pairs w A z L F)

include map tr panel pos in
theoremₛ tagged_prices :
    ∃ G, DirectedPanel_d M d V J G ∧ Samples.Positive_d pairs w d d L G := by
  obtainₛ Q,powQ := ⟪𝒫(d)⟫
  obtainₛ G,fg,rule := ⟪j ∈ J ↦ U ∈ Q | ∀ p, p ∈ U ↔ p ∈ d ∧
    ∃ x, entry_sat_l(p,x,Φ) ∧ Samples.vote_sat_l(F,x,j)⟫ using pairs
  case total =>
    intro j _
    obtainₛ U,cut := ⟪p ∈ d | ∃ x, entry_sat_l(p,x,Φ) ∧ Samples.vote_sat_l(F,x,j)⟫
    exact ⟨U,cut⟩
  case unique => exact fun _ _ X Y h g => Z.1.eq_of_same_members X Y fun p => (h p).trans (g p).symm
  case bound => exact fun _ U _ h => (powQ _).mpr fun p hp => ((h p).mp hp).1
  refine ⟨G,?_,?_⟩
  · obtain_dep ⟨_,_,ff,state⟩ := panel
    intro j hj
    obtain_dep ⟨U,hu,ju⟩ := fg.2.2 _ hj
    obtain_dep ⟨Y,_,jy⟩ := ff.2.2 _ hj
    obtain_dep ⟨sub,nz,⟨a,ha⟩,dir⟩ := (state _ _ jy).1
    have mk x (hx : M.mem x Y) := map.2.2.1 x (sub _ hx) (fun eq => nz (eq ▸ hx))
    have mem p x (px : ent p x Φ) (hx : M.mem x Y) :=
      (((rule _ _).mp ju).2 p).mpr ⟨map.1.1.input_mem_of_pairMember px,x,px,Y,jy,hx⟩
    have get p (hp : M.mem p U) : ∃ x, ent p x Φ ∧ M.mem x Y := by
      obtain_dep ⟨_,x,px,Q,jq,xq⟩ := (((rule _ _).mp ju).2 p).mp hp
      exact ⟨x,px,ff.1.2 _ _ _ jq jy ▸ xq⟩
    obtain_dep ⟨b,ba⟩ := mk _ ha
    have subU := (powQ _).mp hu
    refine ⟨U,ju,⟨subU,fun h => KP.mem_irrefl_d kp d (subU _ h),⟨b,mem _ _ ba ha⟩,?_⟩,
      fun W jw => fg.1.2 _ _ _ jw ju⟩
    intro p hp q hq
    obtain_dep ⟨x,px,hx⟩ := get _ hp
    obtain_dep ⟨y,qy,hy⟩ := get _ hq
    obtain_dep ⟨l,hl,lx,ly⟩ := dir x hx y hy
    obtain_dep ⟨r,rl⟩ := mk _ hl
    exact ⟨r,mem _ _ rl hl,(map.2.2.2 _ _ _ _ rl px).mpr lx,
      (map.2.2.2 _ _ _ _ rl qy).mpr ly⟩
  intro p hp _
  obtain_dep ⟨x,hx,px⟩ := map.1.1.2.2 _ hp
  obtain_dep ⟨n,hn,fr⟩ := pos _ hx (map.2.1 _ _ px)
  refine ⟨n,hn,frequency_mono Z tr ?_ fr⟩
  intro j hj vote
  obtain_dep ⟨U,_,ju⟩ := fg.2.2 _ hj
  exact ⟨U,ju,(((rule _ _).mp ju).2 p).mpr ⟨hp,x,px,vote⟩⟩

theoremₛ prices_from_algebras
    (inh : ∀ d, M.mem d D → ∃ p, M.mem p d)
    (models : ∀ d, M.mem d D →
      ∃ A T z Φ J I L F, BooleanZF.Cba_d pairs A T z ∧ TaggedTop_d pairs d R A T z Φ ∧
        Trials_d pairs w J I L ∧ Panel_d pairs A T z J F ∧ Samples.Positive_d pairs w A z L F) :
    Priced_d pairs w D R := by
  intro d hd
  obtain_dep ⟨A,T,z,Φ,J,I,L,F,base,tag,trial,panel',pos'⟩ := models d hd
  obtain_dep ⟨x,hx⟩ := inh d hd
  obtain_dep ⟨b,hb,top⟩ := tagged_unit Z base tag hx
  obtainₛ V,_gr,rule := ⟪p,q ∈ d | entry_sat_l(p,q,R)⟫ using pairs
  have localMap : TaggedTop_d pairs d V A T z Φ := by
    refine ⟨tag.1,tag.2.1,tag.2.2.1,?_⟩
    intro p q X Y px qy
    exact (rule _ _).trans ⟨fun h => (tag.2.2.2 _ _ _ _ px qy).mp h.2.2,
      fun h => ⟨tag.1.1.input_mem_of_pairMember px,tag.1.1.input_mem_of_pairMember qy,
        (tag.2.2.2 _ _ _ _ px qy).mpr h⟩⟩
  obtain_dep ⟨G,directed,positive⟩ := tagged_prices Z localMap trial panel' pos'
  exact ⟨V,b,J,G,I,L,rule,hb,fun p hp => (rule _ _).mpr ⟨hp,hb,top _ hp⟩,
    directed,trial,positive⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
