import Formalizations.UniversalNull.TapePaths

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
open Compression
variable {Ξ₀ Ξ₁ Υ Ξ ι : M.Domain}
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    {K' A' T' t' W' C' S' c' f' F' E' k' r' : M.Domain}
    (src : Cba_d pairs Y' L' z) (pp : PositivePart_d M Y' L' z B' R')
    (leg' : RandomStage_d pairs w P B' R' b' K' H' z A' T' t' W' C' S' c' f' D' V' F' E' k' Ψ' Φ')
    (col : ColumnMap_d pairs Y' L' z D' V' z f' j)
    (iso : Cbh_d pairs D V z Y' L' z r) (bij : M.IsSetBijectionFromTo pairs r D Y')
variable {Γ₂ Ω Ω₀ Ω₁ Ω₂ ρ₀ ρ₁ ε η' σ' ι' Z₀ : M.Domain}
    (pack : PackedAppend_d M w P h l Φ Ψ r j Ψ' r')
    (new : Cbh_d pairs D V z D' V' z r')

include hw py stage split leg' col iso pack new in
theoremₛ extend_tapes
    (add : ∀ k, M.mem k Ω₁ ↔ M.mem k Ω ∨ k = i)
    (last : Channel_d pairs w Ω₂ w i l)
    (route : ∀ a, M.mem a Ω → ∀ f, Channel_d pairs w Ω₂ w a f →
      ∃ g, Channel_d pairs w Ω₀ w a g ∧ Composite_d M g h f)
    (prev : TapeMoves_d pairs w P Ω Ω₀ Ψ r Γ')
    (lift : ∀ σ τ, ent σ τ Γ₁' → ∃ γ, ent σ γ Γ' ∧ Equivariant_d M j γ τ)
    (event : ∀ σ τ, ent σ τ Γ₁' → ∀ A B x y, KeyEvent_d M P i σ A B →
      ent A x Ψ' → ent B y Ψ' → ent x y τ) :
    TapeMoves_d pairs w P Ω₁ Ω₂ Ψ r' Γ₁' := by
  intro σ τ st k hk n ch A B x y ca cb pre ax by'
  rcases (add _).mp hk with old|rfl
  · obtain_dep ⟨m,cm,comp⟩ := route _ old _ ch
    obtain_dep ⟨γ,sg,eq⟩ := lift _ _ st
    obtain_dep ⟨u,au,ux⟩ :=
      left_tape Z hw py stage split col iso pack new cm.1.1 comp ca ax
    obtain_dep ⟨v,bv,vy⟩ :=
      left_tape Z hw py stage split col iso pack new cm.1.1 comp cb by'
    exact eq _ _ _ _ (prev _ _ sg _ old _ cm _ _ _ _ ca cb pre au bv) ux vy
  obtain rfl := channel_unique Z ch last
  exact event _ _ st _ _ _ _ pre (right_tape Z leg' pack new ca ax)
    (right_tape Z leg' pack new cb by')

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
