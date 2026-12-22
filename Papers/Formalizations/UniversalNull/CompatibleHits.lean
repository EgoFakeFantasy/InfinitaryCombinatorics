import Formalizations.UniversalNull.KeyRectangle

/-! A common positive rectangle from the pullback of the two random columns. -/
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

include hw bs stage part bs₀ old pos leg back in
/-- The fixed factor is compatible with the lifted test already if every
possible translate of the starting condition lies below its projection. -/
theoremₛ compatible_hits (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (hu : M.mem u I₀) (hs : M.mem s₀ B) (si : ent s₀ i π) (hi : M.mem i B₀)
    (below : ∀ σ γ p, ent σ γ Γ → ent q₀ p γ → ent p i R₀) :
    ∃ x v d, ent u x Δ₄ ∧ ent s₀ v Φ ∧ Meet_d pairs D V x v d ∧ d ≠ z := by
  obtain_dep ⟨π₀,first⟩ := stage_columns_section Z old bs₀ pos
  obtain_dep ⟨π₁,second⟩ := stage_columns_section Z stage bs part
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₀,_⟩ := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  have mem₀ t (ht : M.mem t I₀) := ((pos.1 t).mp ht).1
  have mem t (ht : M.mem t I) := ((part.1 t).mp ht).1
  obtain_dep ⟨r,hr,ru,_,_,_,_,σ,γ,p,y,_,_,_,_,sg,qp,py',ry,_⟩ :=
    hits _ hn _ hu (ba₀.order.refl _ (mem₀ _ hu))
  obtain_dep ⟨a,ha,ia⟩ := first.2.1.2.2 _ hi
  obtain_dep ⟨v,hv,sv⟩ := second.2.1.2.2 _ hs
  obtain_dep ⟨x,hx,ux⟩ := leg.2.1.2.2 _ hu
  have ya := (first.2.2.2 _ _ _ _ (first.2.2.1 _ _ py') ia).mpr (below _ _ _ sg qp)
  have ra := ba₀.order.trans _ _ _ (mem₀ _ hr) (mem₀ _ (first.2.1.output_mem_of_pairMember py'))
    (mem₀ _ ha) ry ((pos.2 _ _).mp ya).2.2
  obtain_dep ⟨l,hl,lv,lr⟩ := leg.1.2.2.2 _ _ (back _ _ _ _ si ia sv) _ hr
    ((pos.2 _ _).mpr ⟨hr,ha,ra⟩)
  have lx := (leg.2.2.2 _ _ _ _ lr ux).mpr ((pos.2 _ _).mpr ⟨hr,hu,ru⟩)
  obtain_dep ⟨d,meet⟩ := ba.meet x v (mem _ hx) (mem _ hv)
  have ld := (meet.2 _ (mem _ hl)).mpr ⟨((part.2 _ _).mp lx).2.2,((part.2 _ _).mp lv).2.2⟩
  refine ⟨x,v,d,ux,sv,meet,?_⟩
  intro eq
  exact ((part.1 _).mp hl).2 (ba.order.antisymm _ _ (mem _ hl) ba.bot_mem
    (eq ▸ ld) (ba.bot_le _ (mem _ hl)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
