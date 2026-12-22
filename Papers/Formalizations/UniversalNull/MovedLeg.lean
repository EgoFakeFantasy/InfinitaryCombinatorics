import Formalizations.UniversalNull.LocalCompression
import Formalizations.UniversalNull.FixedMotion
import Formalizations.UniversalNull.GridMotion

/-! Equivariance on the positive parts suffices to transport a rectangle below a given condition. -/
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

section
variable (M : Structure.{u})

/-- A smaller condition can be obtained using the old base and a fixed factor. -/
set_predicate UnderLeg_d / underLeg_m (B R B₀ R₀ π Δ r q₀ q₁ s i) in M :=
  ⟪q₀ ∈ B₀ ∧ entry_sat_l(q₀,q₁,Δ) ∧ entry_sat_l(s,i,π) ∧ entry_sat_l(q₀,i,R₀) ∧
    ∀ p ∈ B, entry_sat_l(p,q₁,R) → entry_sat_l(p,s,R) → entry_sat_l(p,r,R)⟫

set_predicate AlongLeg_d / alongLeg_m (B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s) in M :=
  ⟪∀ σ γ, entry_sat_l(σ,γ,Γ₀) → ∃ τ α β, entry_sat_l(σ,τ,Γ₁) ∧
    partAut_sat_l(B₀,R₀,b₀,γ,α) ∧ partAut_sat_l(B,R,b,τ,β) ∧
    equivariant_sat_l(Δ,α,β) ∧ entry_sat_l(s,s,β)⟫
end

variable (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (under : UnderLeg_d M B R B₀ R₀ π Δ r q₀ q₁ s i)
    (along : AlongLeg_d M B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s)

include ps under in
theoremₛ moved_below (ord : Cond_order_d M B₀ R₀ B₀)
    (src : PartAut_d M B₀ R₀ b₀ γ α) (dst : PartAut_d M B R b τ β)
    (equiv : Equivariant_d M Δ α β) (stay : ent s s β) (qp : ent q₀ p γ) :
    ent p i R₀ := by
  obtain ⟨hq,_,si,qi,_⟩ := under
  have hi := ps.1.1.output_mem_of_pairMember si
  obtain_dep ⟨l,li⟩ := src.1.onto _ hi
  have hl := (src.1.domain _ _ li).1
  obtain_dep ⟨u,_,lu⟩ := ps.2.1.2.2 _ hl
  obtain_dep ⟨v,_,iv⟩ := ps.2.1.2.2 _ hi
  have sv := (ps.2.2.2 _ _ _ _ si iv).mpr (ord.refl i hi)
  have su := (dst.1.order _ _ _ _ stay (equiv _ _ _ _ li lu iv)).mpr sv
  have il := (ps.2.2.2 _ _ _ _ si lu).mp su
  exact (src.1.order _ _ _ _ ((src.2.2 _ _).mpr ⟨hq,qp⟩) li).mp
    (ord.trans _ _ _ hq hi hl qi il)

include under along in
theoremₛ moved_leg (hr : M.mem r B) (sg : ent σ γ Γ₀)
    (qp : ent q₀ p γ) (pj : ent p j Δ) :
    ∃ τ y, ent σ τ Γ₁ ∧ ent r y τ ∧ M.mem y B ∧
      ∀ v, M.mem v B → ent v j R → ent v s R → ent v y R := by
  obtain_dep ⟨τ,α,β,st,src,dst,equiv,stay⟩ := along _ _ sg
  obtain ⟨hq,qq,_,_,low⟩ := under
  have qj := equiv _ _ _ _ ((src.2.2 _ _).mpr ⟨hq,qp⟩) qq pj
  obtain_dep ⟨y,ry⟩ := dst.1.total _ hr
  refine ⟨τ,y,st,((dst.2.2 _ _).mp ry).2,(dst.1.domain _ _ ry).2,?_⟩
  intro v hv vj vs
  obtain_dep ⟨t,tv⟩ := dst.1.onto _ hv
  exact (dst.1.order _ _ _ _ tv ry).mp (low t (dst.1.domain _ _ tv).1
    ((dst.1.order _ _ _ _ tv qj).mpr vj) ((dst.1.order _ _ _ _ tv stay).mpr vs))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
