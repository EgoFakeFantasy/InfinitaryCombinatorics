import Formalizations.UniversalNull.LiftHits
import Formalizations.UniversalNull.StageColumnsSection

/-! Use early compression above an arbitrary old rectangle in the larger extension. -/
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
variable (small : fin L) (hN : M.mem N w) (lay : Layout_d M P a₀ N L)

include hw py onto bs stage part bs₀ old pos path leg res grid small hN lay in
/-- The residual, all the target tests and the extra fixed factor are
realized below a single condition of the larger base. -/
theoremₛ quiet_above (hp : M.mem X I) (no : ¬ HasRectangle_d M I J Δ₄ Φ X)
    (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (ux : ent u x Δ₄) (sv : ent s₀ v Φ) (meet : Meet_d pairs D V x v d₁) (nz : d₁ ≠ z) :
    ∃ m Q σ γ q' j' p, M.mem m w ∧ fn Q L P ∧ Sends_d pairs w P L Q m σ ∧
      ent σ γ Γ ∧ ent q₀ q' γ ∧ ent q' j' Δ ∧ M.mem p B ∧ ent p j' R ∧ ent p s₀ R ∧
      Misses_d M w P B R b X L Q m p := by
  obtain_dep ⟨Y,N',copies,_,r,hr,rd,avoid⟩ :=
    grid_residual Z hw py enum onto bs stage part bs₀ old pos path leg res grid small hp no
      (res _ _ ux) sv meet nz
  obtain_dep ⟨n,hn,d,hd,dr,quiet⟩ :=
    grid_bound Z hw py enum onto bs stage part small copies hr avoid
  obtain_dep ⟨π,sec⟩ := stage_columns_section Z stage bs part
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  have mem y (hy : M.mem y I) := ((part.1 y).mp hy).1
  have dd := alg.order.trans _ _ _ (mem _ hd) (mem _ hr) meet.1 dr rd
  obtain ⟨dx,dv⟩ := (meet.2 d (mem _ hd)).mp dd
  obtain_dep ⟨t',ht,td,m,hm,nm,Q,σ,γ,q',j',y,U,v',fq,send,sg,qq,qj,jy,ty,ev,uv,tv⟩ :=
    hit_above Z stage part old pos path leg res hits ux hd dx hn
  obtain_dep ⟨p,pb,tp⟩ := sec.1.1.2.2 _ ht
  have below j y (jy : ent j y Φ) (ty : ent t' y V) : ent p j R :=
    (sec.2.2.2 _ _ _ _ tp jy).mp
      ((part.2 _ _).mpr ⟨ht,sec.2.1.output_mem_of_pairMember jy,ty⟩)
  refine ⟨m,Q,σ,γ,q',j',p,hm,fq,send,sg,qq,qj,pb,below _ _ jy ty,below _ _ sv ?_,?_⟩
  · exact alg.order.trans _ _ _ (mem _ ht) (mem _ hd)
      (mem _ (sec.2.1.output_mem_of_pairMember sv)) td dv
  exact miss_event Z hw py enum onto stage part grid small hN lay sec quiet hm nm fq ev uv hd ht
    td tv tp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
