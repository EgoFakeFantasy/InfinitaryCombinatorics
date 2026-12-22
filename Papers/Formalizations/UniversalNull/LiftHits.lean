import Formalizations.UniversalNull.TailHits
import Formalizations.UniversalNull.GridAvoid

/-! Compression witnesses along arbitrary complete changes of the base. -/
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

include stage part old pos path leg res in
/-- A refinement in the larger random algebra need not be old. Project it,
choose the move below its projection, and then lift that refinement. -/
theoremₛ hit_above (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (ux : ent u x Δ₄) (hd : M.mem d I) (dx : ent d x V) (hn : M.mem n w) :
    ∃ r, M.mem r I ∧ ent r d V ∧ ∃ m, M.mem m w ∧ M.MemberSubset n m ∧
    ∃ Q σ γ q' j' y U v, fn Q L P ∧ Sends_d pairs w P L Q m σ ∧
      ent σ γ Γ ∧ ent q₀ q' γ ∧ ent q' j' Δ ∧ ent j' y Φ ∧ ent r y V ∧
      Prefix.Event_d M P L O o e m Q U ∧ ent U v Ψ ∧ ent r v V := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₀,_⟩ := old
  obtain_dep ⟨i,hi,di⟩ := leg.1.1.2.2 _ hd
  have iu := (leg.2.2.2 _ _ _ _ di ux).mp
    ((part.2 _ _).mpr ⟨hd,leg.2.1.output_mem_of_pairMember ux,dx⟩)
  obtain_dep ⟨r',hr',ri,m,hm,nm,Q,σ,γ,q',y',U,v',fq,send,sg,qq,col,ry,ev,val,rv⟩ :=
    hits _ hn _ hi ((pos.2 _ _).mp iu).2.2
  obtain_dep ⟨r,hr,rd,rr⟩ := leg.1.2.2.2 _ _ di _ hr' ((pos.2 _ _).mpr ⟨hr',hi,ri⟩)
  obtain_dep ⟨t',ht',rt⟩ := leg.2.1.2.2 _ hr'
  have rr' := ((part.2 _ _).mp ((leg.2.2.2 _ _ _ _ rr rt).mpr
    ((pos.2 _ _).mpr ⟨hr',hr',ba₀.order.refl _ ((pos.1 _).mp hr').1⟩))).2.2
  have upper j l (jl : ent j l g) (rj : ent r' j V₀) : ent r l V :=
    ba.order.trans _ _ _ ((part.1 _).mp hr).1 ((part.1 _).mp ht').1
      (path.1.function.output_mem_of_pairMember jl) rr'
      (path.1.toBh_d.mono_l pairs ba₀.toBoolean_d ba.toBoolean_d (res _ _ rt) jl rj)
  obtain_dep ⟨j',y,qj,jy,yy⟩ := path.2.1 _ _ col
  obtain_dep ⟨v,uv,vv⟩ := path.2.2 _ _ val
  exact ⟨r,hr,((part.2 _ _).mp rd).2.2,m,hm,nm,Q,σ,γ,q',j',y,U,v,fq,send,sg,qq,qj,jy,
    upper _ _ yy ry,ev,uv,upper _ _ vv rv⟩

include stage part old pos path leg res in
theoremₛ lift_hits (hits : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ q₀ u)
    (ux : ent u x Δ₄)
    (lift : ∀ σ γ q' j', ent σ γ Γ → ent q₀ q' γ → ent q' j' Δ →
      ∃ τ, ent σ τ Γ₁ ∧ ent q₁ j' τ) :
    TailHits_d pairs w P D V Φ Ψ I L O o e Γ₁ q₁ x := by
  intro n hn d hd dx
  obtain_dep ⟨r,hr,rd,m,hm,nm,Q,σ,γ,q',j',y,U,v,fq,send,sg,qq,qj,jy,ry,ev,uv,rv⟩ :=
    hit_above Z stage part old pos path leg res hits ux hd dx hn
  obtain_dep ⟨τ,st,tj⟩ := lift _ _ _ _ sg qq qj
  exact ⟨r,hr,rd,m,hm,nm,Q,σ,τ,j',y,U,v,fq,send,st,tj,jy,ry,ev,uv,rv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
