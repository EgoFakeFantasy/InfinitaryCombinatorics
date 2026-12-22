import Formalizations.UniversalNull.RandomTrace
import Formalizations.UniversalNull.Main

/-! A geometric null cover from arbitrarily late hits at greater depths. -/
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
open RandomInput

section
variable (M : Structure.{u})
set_predicate LayerKey_d / layerKey_m (v α i n b) in M :=
  ⟪∃ s t, kpair_sat_l(s,α,i) ∧ kpair_sat_l(t,n,b) ∧ kpair_sat_l(v,s,t)⟫

set_predicate LayerEntry_d / layerEntry_m (H α i n b) in M :=
  ⟪∃ v ∈ H, LayerKey_d(v,α,i,n,b)⟫

set_predicate Reached_d / reached_m (w T H α i n x) in M :=
  ⟪∃ b ∈ T, LayerEntry_d(H,α,i,n,b) ∧ inTree_sat_l(w,b,x)⟫
end

include Z in
theoremₛ layer_key (α i n b : M.Domain) : ∃ v, LayerKey_d M v α i n b := by
  obtain_dep ⟨s,hs⟩ := (pairs).total α i
  obtain_dep ⟨t,ht⟩ := (pairs).total n b
  obtain_dep ⟨v,hv⟩ := (pairs).total s t
  exact ⟨v,s,t,hs,ht,hv⟩

theorem key_injective (a : LayerKey_d M v α i n b) (c : LayerKey_d M v β j m u) :
    α = β ∧ i = j ∧ n = m ∧ b = u := by
  obtain ⟨s,t,hs,ht,hv⟩ := a
  obtain ⟨s',t',hs',ht',hv'⟩ := c
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hv'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hs hs'
  exact ⟨rfl,rfl,kpair_injective_l M ht ht'⟩

include Z in
theoremₛ key_unique (a : LayerKey_d M v α i n b) (c : LayerKey_d M u α i n b) : v = u := by
  obtain ⟨s,t,hs,ht,hv⟩ := a
  obtain ⟨s',t',hs',ht',hv'⟩ := c
  have es := kpair_unique_l M Z.1 hs hs'
  have et := kpair_unique_l M Z.1 ht ht'
  subst s' t'
  exact kpair_unique_l M Z.1 hv hv'

/- The coded clopens are traces on the old reals. A hit need not give a unique depth. -/
include hw py in
theoremₛ trace_limsup (series : Series pairs w P W) (sub : M.MemberSubset X P)
    (mono : ∀ α, M.mem α a → ∀ i, M.mem i w → ∀ n, M.mem n w →
      ∀ j, M.mem j w → M.mem n j → ∀ b, M.mem b T → LayerEntry_d M H α i n b →
        ∀ c, M.mem c T → LayerEntry_d M H α i j c → M.MemberSubset b c)
    (visits : ∀ x, M.mem x X → ∀ l, M.mem l w → ∃ α, M.mem α a ∧
      ∃ i, M.mem i w ∧ ¬ M.mem i l ∧ ∃ n, M.mem n w ∧ Reached_d M w T H α i n x ∧
        ∃ j, M.mem j w ∧ M.mem n j ∧ ∃ c, M.mem c T ∧ LayerEntry_d M H α i j c ∧
          ∃ U, ent i U W ∧ Expand_d M w P c U) :
    Null_d pairs w P X := by
  apply limsup_null Z hw py series sub
  intro x hx l hl
  obtain_dep ⟨α,ha,i,hi,il,n,hn,⟨b,hb,ab,tree⟩,j,hj,nj,c,hc,ac,U,iu,ex⟩ :=
    visits x hx l hl
  refine ⟨i,hi,il,U,iu,(ex x).mpr ⟨sub x hx,?_⟩⟩
  intro m hm
  obtain_dep ⟨y,hy,xy⟩ := tree m hm
  exact ⟨y,mono α ha i hi n hn j hj nj b hb ab c hc ac y hy,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
