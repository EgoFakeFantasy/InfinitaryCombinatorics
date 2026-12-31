import Formalizations.UniversalNull.CompressionUp
import Formalizations.UniversalNull.LocalDensity

/-! The same equivariant rectangle argument both preserves compression and yields local density. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)
variable {Γ₀ x₁ y₁ v₁ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate InvariantAt_d / invariantAt_m (w P B R b A T C X i Γ) in M using Λ :=
  ⟪∀ σ τ, entry_sat_l(σ,τ,Γ) → localOnly_sat_l(w,P,i,σ) →
    ∃ ρ, keyInvariant_sat_l(w,P,B,R,b,A,T,C,X,i,σ,ρ) ∧
      ∀ p ∈ B, ∀ v, entry_sat_l(p,v,τ) → entry_sat_l(v,p,ρ)⟫

variable (M : Structure.{u}) in
set_predicate DenseLeg_d / denseLeg_m (B R b B₀ R₀ b₀ π Δ Γ₀ Γ₁) in M :=
  ⟪∀ r ∈ B, ∃ q₀ q₁ s i, underLeg_sat_l(B,R,B₀,R₀,π,Δ,r,q₀,q₁,s,i) ∧
    alongLeg_sat_l(B,R,b,B₀,R₀,b₀,Δ,Γ₀,Γ₁,s)⟫

theoremₛ local_leg (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (ord : Cond_order_d M B₀ R₀ B₀)
    (under : UnderLeg_d M B R B₀ R₀ π Δ r q₀ q₁ s i)
    (along : AlongLeg_d M B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s)
    (inv : InvariantAt_d pairs w P B R b A T C X i₁ Γ₁) :
    LocalLeg_d pairs w P B R b A T C X i₁ B₀ R₀ Γ₀ π Δ r q₀ := by
  have u := under
  obtain ⟨hq,qq,si,_,low⟩ := u
  refine ⟨hq,q₁,s,i,qq,si,low,?_⟩
  intro σ γ sg local'
  obtain_dep ⟨τ,α,β,st,src,dst,eq,stay⟩ := along _ _ sg
  obtain_dep ⟨ρ,fix,rev⟩ := inv _ _ st local'
  have pull x y (xy : ent x y β) := rev x (dst.1.domain _ _ xy).1 y ((dst.2.2 _ _).mp xy).2
  refine ⟨fun _ qp => moved_below Z ps under ord src dst eq stay qp,ρ,fix,pull _ _ stay,?_⟩
  exact fun p j qp pj => pull _ _ (eq _ _ _ _ ((src.2.2 _ _).mpr ⟨hq,qp⟩) qq pj)

include hw py onto bs stage part bs₀ old pos path leg res back in
theoremₛ compression_leg (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (dense : DenseLeg_d M B R b B₀ R₀ b₀ π Δ Γ₀ Γ₁)
    (comp : Compresses_d pairs w P B₀ D₀ V₀ Φ₀ Ψ₀ I₀ Γ₀) :
    Compresses_d pairs w P B D V Φ Ψ I Γ₁ ∧
    ∀ i, M.mem i w → ∀ X, M.mem X I → InvariantAt_d pairs w P B R b A T C X i Γ₁ →
      HasRectangle_d M I J Δ₄ Φ X := by
  constructor
  · intro r hr i hi U cu ne d hd
    obtain_dep ⟨q₀,q₁,s,j,un,mv⟩ := dense _ hr
    exact compression_up Z hw bs stage part bs₀ old pos path leg res back ps un mv hr hi cu
      (comp _ un.1 _ hi U cu ne d hd)
  intro i hi X hx inv
  apply local_density Z hw py enum onto bs stage part bs₀ old pos path leg res back ps comp hi hx
  intro r hr
  obtain_dep ⟨q₀,q₁,s,j,un,mv⟩ := dense _ hr
  exact ⟨q₀,local_leg Z ps old.1 un mv inv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
