import Formalizations.UniversalNull.CompressionLeg

/-! Project the actual successful tails, including both the column and the
clopen event. An arbitrary stronger condition downstairs lifts before the move. -/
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
variable {Γ₀ : M.Domain}
variable (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (exactLeg : ∀ i j, ent i j Δ₄ ↔ M.mem i I₀ ∧ ent i j g)

include stage part pos path leg exactLeg in
theoremₛ project_test (hr : M.mem r I) (rt : ent r s₁ q) (jv : ent j v g)
    (rv : ent r v V) : ent s₁ j V₀ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  have hj : M.mem j I₀ := by
    refine (pos.1 _).mpr ⟨path.1.function.input_mem_of_pairMember jv,?_⟩
    intro eq
    have vz := path.1.function.1.2 _ _ _ jv (show ent j z g by rw [eq]; exact path.1.zero)
    have rr := (part.1 _).mp hr
    exact rr.2 (alg.order.antisymm _ _ rr.1 alg.bot_mem (vz ▸ rv) (alg.bot_le _ rr.1))
  have jv' := (exactLeg _ _).mpr ⟨hj,jv⟩
  exact ((pos.2 _ _).mp ((leg.2.2.2 _ _ _ _ rt jv').mp
    ((part.2 _ _).mpr ⟨hr,leg.2.1.output_mem_of_pairMember jv',rv⟩))).2.2

include stage part old pos path leg ps exactLeg in
theoremₛ project_tail (hits : TailHits_d pairs w P D V Φ Ψ I L O o e Γ q₁ u)
    (move : ∀ σ γ p, ent σ γ Γ → ent q₁ p γ →
      ∃ γ₀ p₀, ent σ γ₀ Γ₀ ∧ ent q₀ p₀ γ₀ ∧ ent p₀ p Δ)
    (ux : ent u x q) : TailHits_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ L O o e Γ₀ q₀ x := by
  have one := stage
  have two := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,cols,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map₀,cols₀,_⟩ := two
  intro n hn d hd dx
  obtain_dep ⟨a,ha,au,ad⟩ := leg.1.2.2.2 _ _ ux _ hd
    ((pos.2 _ _).mpr ⟨hd,leg.1.1.output_mem_of_pairMember ux,dx⟩)
  obtain_dep ⟨r,hr,ra,m,hm,nm,Q,σ,γ,p,y,U,v,fq,send,sg,qp,py',ry,ev,uv,rv⟩ :=
    hits n hn a ha ((part.2 _ _).mp au).2.2
  obtain_dep ⟨t,ht,rt⟩ := leg.1.1.2.2 _ hr
  have td := leg.1.2.2.1 _ _ _ _ rt ad ((part.2 _ _).mpr ⟨hr,ha,ra⟩)
  obtain_dep ⟨γ₀,p₀,sg₀,qp₀,pp⟩ := move σ γ p sg qp
  obtain_dep ⟨y₀,_,py₀⟩ := cols₀.2.2 _ (ps.2.1.input_mem_of_pairMember pp)
  obtain_dep ⟨p',y',pp',py'',yy'⟩ := path.2.1 _ _ py₀
  have e₁ := ps.2.1.1.2 _ _ _ pp' pp
  subst p'
  have yy : ent y₀ y g := cols.1.2 _ _ _ py'' py' ▸ yy'
  obtain_dep ⟨v₀,_,uv₀⟩ := map₀.1 _ (map.2 _ _ uv).1
  obtain_dep ⟨v',uv',vv'⟩ := path.2.2 _ _ uv₀
  have vv : ent v₀ v g := (map.2 _ _ uv').2.2.1 _ uv ▸ vv'
  exact ⟨t,ht,((pos.2 _ _).mp td).2.2,m,hm,nm,Q,σ,γ₀,p₀,y₀,U,v₀,fq,send,sg₀,qp₀,py₀,
    project_test Z stage part pos path leg exactLeg hr rt yy ry,ev,uv₀,
    project_test Z stage part pos path leg exactLeg hr rt vv rv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
