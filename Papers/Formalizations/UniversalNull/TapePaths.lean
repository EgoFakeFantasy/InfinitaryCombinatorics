import Formalizations.UniversalNull.TapeMotion
import Formalizations.UniversalNull.PackedAppend

/-! Following a cylinder through the packed isomorphism agrees with the old column on previous tapes and with the new random event on the last tape. -/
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

include hw py stage split col iso pack new in
theoremₛ left_tape (fk : fn m w w) (comp : Composite_d M m h n)
    (cu : Clopen_d M w P U) (read : ReadsTape_d M w P n Ψ r' U v) :
    ∃ y, ReadsTape_d M w P m Ψ r U y ∧ ent y v j := by
  obtain_dep ⟨Y,t,pull,yt,tv⟩ := read
  obtain_dep ⟨B,pre⟩ := bit_pull Z w P m U
  obtain_dep ⟨Q,pq⟩ := bit_pull Z w P h B
  have whole := bit_pull_compose Z py fk split.1.1 comp pre pq
  have eq := Z.1.eq_of_same_members Y Q (fun a => (pull a).trans (whole a).symm)
  subst Q
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := stage
  obtain_dep ⟨x,hx,bx⟩ := cm.1 _ (bit_clopen Z hw py fk pre cu)
  obtain_dep ⟨y,hy,xy⟩ := iso.function.2.2 _ hx
  obtain_dep ⟨u,_,yu⟩ := col.1.1.2.2 _ hy
  have tu := pack.2.1 _ _ _ _ _ _ pq bx yt xy yu
  exact ⟨y,⟨B,x,pre,bx,xy⟩,new.function.1.2 _ _ _ tu tv ▸ yu⟩

include leg' pack new in
theoremₛ right_tape (cu : Clopen_d M w P U) (read : ReadsTape_d M w P l Ψ r' U v) :
    ent U v Ψ' := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := leg'
  obtain_dep ⟨W,t,pull,wt,tv⟩ := read
  obtain_dep ⟨u,_,uu⟩ := cm.1 _ cu
  exact new.function.1.2 _ _ _ (pack.2.2 _ _ _ _ pull uu wt) tv ▸ uu

include col iso pack new in
theoremₛ column_through (pa : ent p a Φ) (ax : ent a x r') :
    ∃ u, ent a u r ∧ ent u x j := by
  obtain_dep ⟨u,hu,au⟩ := iso.function.2.2 _ (new.function.input_mem_of_pairMember ax)
  obtain_dep ⟨t,_,ut⟩ := col.1.1.2.2 _ hu
  exact ⟨u,au,new.function.1.2 _ _ _ (pack.1 _ _ _ _ pa au ut) ax ▸ ut⟩

include col iso pack new in
theoremₛ extend_base_motion (old : MovesBase_d M Γ Φ r Γ')
    (lift : ∀ σ τ, ent σ τ Γ₁' → ∃ γ, ent σ γ Γ' ∧ Equivariant_d M j γ τ) :
    MovesBase_d M Γ Φ r' Γ₁' := by
  intro σ γ τ sg st p q a b x y pq pa qb ax by'
  obtain_dep ⟨μ,sm,eq⟩ := lift _ _ st
  obtain_dep ⟨u,au,ux⟩ := column_through Z col iso pack new pa ax
  obtain_dep ⟨v,bv,vy⟩ := column_through Z col iso pack new qb by'
  exact eq _ _ _ _ (old _ _ _ sg sm _ _ _ _ _ _ pq pa qb au bv) ux vy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
