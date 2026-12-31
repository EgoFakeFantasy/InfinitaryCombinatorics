import Formalizations.UniversalNull.CompatibleHits
import Formalizations.UniversalNull.FocusedMoves
import Formalizations.UniversalNull.KeyRectangle

/-! Local compression at a key and its rectangle consequence for a fixed extra factor. -/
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

section
variable (M : Structure.{u})

/-- The spatial permutation fixes every point outside the prescribed region. -/
set_predicate SupportedAt_d / supportedAt_m (w P i U σ) in M :=
  ⟪∀ k ∈ w, ∀ x ∈ P, ¬ (Formula.satisfies_extensionalEq_iff_eq(k,i) ∧ x ∈ U) →
    Prefix.point_sat_l(σ,k,x,k,x)⟫
end

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate CompressAt_d / compressAt_m (w P D V Φ Ψ I Γ₁ q i U d) in M using Λ :=
  ⟪∃ m ∈ w, ∃ L O o e Γ, finite_sat_l(w,L) ∧
    (∃ N ∈ w, Prefix.layout_sat_l(P,m,N,L)) ∧ Prefix.bits_sat_l(w,L,O,o,e) ∧
    retained_sat_l(w,P,i,U,d,m,L) ∧
    (∀ σ γ, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,γ,Γ₁) ∧ supportedAt_sat_l(w,P,i,U,σ)) ∧
    ∃ u ∈ I, tailHits_sat_l(w,P,D,V,Φ,Ψ,I,L,O,o,e,Γ,q,u)⟫

set_predicate Compresses_d / compresses_m (w P B D V Φ Ψ I Γ₁) in M using Λ :=
  ⟪∀ q ∈ B, ∀ i ∈ w, ∀ U, CantorMass.clopen_sat_l(w,P,U) → (∃ t, t ∈ U) →
    ∀ d ∈ w, CompressAt_d(w,P,D,V,Φ,Ψ,I,Γ₁,q,i,U,d)⟫
end

theoremₛ supported_local (supp : SupportedAt_d M w P i U σ) : LocalOnly_d M w P i σ :=
  fun k hk ne x hx => supp k hk x hx fun t => ne t.1

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate LocalLeg_d / localLeg_m (w P B R b A T C X i B₀ R₀ Γ₁ π Δ r q₀) in M using Λ :=
  ⟪q₀ ∈ B₀ ∧ ∃ q₁ s₀ i₁, entry_sat_l(q₀,q₁,Δ) ∧ entry_sat_l(s₀,i₁,π) ∧
    (∀ p ∈ B, entry_sat_l(p,q₁,R) → entry_sat_l(p,s₀,R) → entry_sat_l(p,r,R)) ∧
    ∀ σ γ, entry_sat_l(σ,γ,Γ₁) → localOnly_sat_l(w,P,i,σ) →
      (∀ a, entry_sat_l(q₀,a,γ) → entry_sat_l(a,i₁,R₀)) ∧
      ∃ ρ, keyInvariant_sat_l(w,P,B,R,b,A,T,C,X,i,σ,ρ) ∧
        entry_sat_l(s₀,s₀,ρ) ∧ ∀ a j', entry_sat_l(q₀,a,γ) → entry_sat_l(a,j',Δ) →
          entry_sat_l(j',q₁,ρ)⟫

include hw py onto bs stage part bs₀ old pos path leg res back in
theoremₛ local_rectangle (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (hp : M.mem X I) (strong : Robust_d pairs w P B R b X U d r)
    (loc : LocalLeg_d pairs w P B R b A T C X i B₀ R₀ Γ₁ π Δ r q₀)
    (compress : CompressAt_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ Γ₁ q₀ i U d) :
    HasRectangle_d M I J Δ₄ Φ X := by
  obtain_dep ⟨m,hm,L,O,o,e,Γ,small,⟨N,hN,lay⟩,grid,kept,action,u,hu,hits⟩ := compress
  obtain_dep ⟨_,q₁,s₀,i₁,_,si,low,act⟩ := loc
  have move σ γ (sg : ent σ γ Γ) :=
    act _ _ (action _ _ sg).1 (supported_local (action _ _ sg).2)
  obtain_dep ⟨x,v,h,ux,sv,meet,nz⟩ := compatible_hits Z hw bs stage part bs₀ old pos leg back
    hits hu (ps.1.1.input_mem_of_pairMember si) si (ps.1.1.output_mem_of_pairMember si)
    (fun σ γ a sg => (move σ γ sg).1 a)
  exact retained_rectangle Z hw py enum onto bs stage part bs₀ old pos path leg res grid small hN lay
    hm kept hp hits ux sv meet nz (fun σ γ sg => (move σ γ sg).2) strong low

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
