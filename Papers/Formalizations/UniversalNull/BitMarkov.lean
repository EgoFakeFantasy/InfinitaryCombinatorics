import Formalizations.UniversalNull.BitRectangle

/-! Internal Markov bound for sections. If the packed open set has mass at most 2⁻⁽ᵏ⁺ʳ⁾, horizontal points with a vertical clopen witness of mass above 2⁻ʳ form an open set of mass at most 2⁻ᵏ. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate HighSection_d / highSection_m (w P f g U r B) in M using I₀ :=
  ⟪∃ H, (∀ X, X ∈ H ↔ CantorMass.clopen_sat_l(w,P,X) ∧ ¬ CantorMass.tiny_sat_l(w,r,X)) ∧
    rectBase_sat_l(w,P,f,g,U,H,B)⟫

theoremₛ high_section (w P f g U r : M.Domain) : ∃ B, HighSection_d pairs w P f g U r B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ H,cut := ⟪X ∈ Q | CantorMass.clopen_sat_l(w,P,X) ∧ ¬ CantorMass.tiny_sat_l(w,r,X)⟫ using pairs
  obtain_dep ⟨B,base⟩ := rect_base Z w P f g U H
  exact ⟨B,H,fun X => (cut X).trans ⟨And.right,fun h => ⟨(pq X).mpr h.1.1,h⟩⟩,base⟩

variable (split : BitSplit_d pairs w f g)
include hw py split

theoremₛ section_markov (hk : M.mem k w) (hr : M.mem r w) (kr : plus l k r)
    (light : Light_d pairs w P l U) (high : HighSection_d pairs w P f g U r B) :
    Error_d pairs w P k B := by
  obtain_dep ⟨H,wide,base⟩ := high
  refine ⟨rect_base_open base,?_⟩
  intro C cc sub
  apply Classical.byContradiction
  intro big
  obtain_dep ⟨n,hn,dec,atWord⟩ := uniform_base Z hw py base cc sub
  obtain_dep ⟨h,inj,attach⟩ := select_prefix Z hw split hn
  obtain_dep ⟨V,core⟩ := universal_fibre Z w P h U
  have vl := fibre_light Z hw py (ZF.ordinalAddition_mem_omega zf pairs hw hk hr kr) inj light core
  obtain_dep ⟨m,nr,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hr)
  obtain_dep ⟨a,ha,_,no⟩ := Prefix.good_word Z hw py hn hk hr nr kr vl dec big
  obtain_dep ⟨A,X,hX,rect,inside⟩ := atWord a ha
  obtain ⟨cx,large⟩ := (wide X).mp hX
  obtain_dep ⟨Y,slice⟩ := Prefix.slice_exists Z w P n a X
  refine no Y ⟨Prefix.push_clopen Z hw py hn slice cx,?_,?_,
    fun tiny => large ((Prefix.tiny_slice Z hw py hn hr nr cx.1 slice).mpr tiny)⟩
  · intro t ht
    obtain_dep ⟨tp,y,hy,at'⟩ := (slice t).mp ht
    refine (core t).mpr ⟨tp,?_⟩
    intro z hz b
    obtain_dep ⟨x,rx⟩ := bit_read Z split.1.1 z
    obtain_dep ⟨v,rv⟩ := bit_read Z split.2.1.1 z
    have sec := attach z x v t rx rv b
    have ev := Prefix.injective Z hw py ((py v).mpr rv.1) (cx.1 y hy) sec ⟨sec.1,at'.2⟩
    exact rect.2.2 z hz x (inside x ((py x).mpr rx.1) (link at'.1 (flip sec.1)))
      v (ev.symm ▸ hy) rx rv
  intro t ht
  obtain_dep ⟨_,y,_,at'⟩ := (slice t).mp ht
  exact at'.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
