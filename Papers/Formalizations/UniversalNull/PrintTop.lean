import Formalizations.UniversalNull.NumberTop
import YesMetaZFC.SetTheory.HereditaryAlgebra
import Formalizations.UniversalNull.LayoutArrows

/-! Reindex an arbitrary small complete algebra on its positive elements. Every ordinal tag, including repeated names of the same element, is recovered exactly. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (rk : Or_subset_rank_d pairs X θ r) (num : TaggedTop_d pairs E v A T z f)
    (names : NamesTop_d M X A z N)
    (tags : ∀ x j, ent x j h ↔ ∃ α b, ent α j r ∧ ent x b f ∧ ent α b N)
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k)
    (ak : M.mem a k) (layer : H_d pairs k H)

include rk num names tags in
theoremₛ print_read (α x : M.Domain) : TagValue_d M r h f α x ↔ ent α x N := by
  constructor
  · rintro ⟨p,n,px,pn,an⟩
    obtain_dep ⟨β,y,bn,py,by'⟩ := (tags _ _).mp pn
    obtain rfl := rk.2.1.1.2 _ _ _ an bn
    obtain rfl := num.1.1.1.2 _ _ _ px py
    exact by'
  intro ax
  obtain ⟨ha,hx,nz⟩ := names.1 _ _ ax
  obtain_dep ⟨n,_,an⟩ := rk.2.1.1.1.2.2 _ ha
  obtain_dep ⟨p,px⟩ := num.2.2.1 _ hx nz
  exact ⟨p,n,px,(tags _ _).mpr ⟨α,x,an,px,ax⟩,an⟩

include rk num names tags in
theoremₛ printable (hθ : M.mem θ k) (ea : M.MemberSubset E a)
    (alg : BooleanZF.Cba_d pairs A T z) (live : ∃ x, M.mem x A ∧ x ≠ z)
    (pf : Probability_d pairs w A T z σ) : Printable_d pairs w a k θ E v h := by
  refine ⟨hθ,ea,?_,?_,?_,A,T,z,f,σ,alg,num,pf⟩
  · obtain_dep ⟨x,hx,nz⟩ := live
    obtain_dep ⟨p,px⟩ := num.2.2.1 _ hx nz
    have hp := num.1.1.input_mem_of_pairMember px
    exact ⟨p,hp,ea _ hp⟩
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := num.1.1.2.2 _ hp
    obtain_dep ⟨α,ax⟩ := names.2.2 _ hx (num.2.1 _ _ px)
    obtain_dep ⟨n,hn,an⟩ := rk.2.1.1.1.2.2 _ (names.1 _ _ ax).1
    exact ⟨n,hn,(tags _ _).mpr ⟨α,x,an,px,ax⟩⟩
  intro p _ q _ n _ pn qn
  obtain_dep ⟨α,x,an,px,ax⟩ := (tags _ _).mp pn
  obtain_dep ⟨β,y,bn,qy,by'⟩ := (tags _ _).mp qn
  obtain rfl := rk.2.1.1.2 _ _ _ an bn
  obtain rfl := names.2.1 _ _ _ ax by'
  exact num.1.2 _ _ _ px qy

include hw reg wk layer in
theoremₛ template_small (tp : Template_d M d θ E v h W)
    (th : M.mem θ H) (eh : M.mem E H) (vh : M.mem v H) (hh : M.mem h H) (wh : M.mem W H) :
    M.mem d H := by
  obtain_dep ⟨p,q,t,dp,pq,qt,tw⟩ := tp
  exact ZFC.h_kpair_l Z hw reg wk layer dp th
    (ZFC.h_kpair_l Z hw reg wk layer pq eh
      (ZFC.h_kpair_l Z hw reg wk layer qt vh (ZFC.h_kpair_l Z hw reg wk layer tw hh wh)))

include hw reg wk ak layer rk names in
theoremₛ print_top (hθ : M.mem θ k) (wh : M.mem W H) (small : card A a)
    (alg : BooleanZF.Cba_d pairs A T z) (live : ∃ x, M.mem x A ∧ x ≠ z)
    (pf : Probability_d pairs w A T z σ) :
    ∃ d E v h f, M.mem d H ∧ Template_d M d θ E v h W ∧ Printable_d pairs w a k θ E v h ∧
      TaggedTop_d pairs E v A T z f ∧ ∀ α x, TagValue_d M r h f α x ↔ ent α x N := by
  obtain_dep ⟨E,v,f,ea,ve,num⟩ := number_top Z small T z
  obtain_dep ⟨h,bound,tags⟩ := number_tags Z rk num N
  obtain_dep ⟨d,tp⟩ := template_exists Z θ E v h W
  have th := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer hθ
  have ah := ZF.h_ordinal_l pairs zf reg.isLimitOrdinal layer ak
  have eh := ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer ah E ea
  have vh : M.mem v H := by
    apply ZFC.h_relation_l Z hw reg wk layer eh eh
    intro p hp
    obtain_dep ⟨x,y,px⟩ := ve.1 _ hp
    obtain ⟨hx,hy⟩ := ve.2 x y ⟨p,px,hp⟩
    exact ⟨x,hx,y,hy,px⟩
  have hh := ZFC.h_relation_l Z hw reg wk layer eh th bound
  exact ⟨d,E,v,h,f,template_small Z hw reg wk layer tp th eh vh hh wh,tp,
    printable Z rk num names tags hθ ea alg live pf,num,print_read Z rk num names tags⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
