import Formalizations.UniversalNull.ThreadMotion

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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}

include up in
theoremₛ principal_motion (ag : Aut_d M K₀ V₀ K₀ g)
    (read : ∀ a b, ent a b g → (M.mem p a ↔ M.mem q b))
    (px : ent p x Φ) (qy : ent q y Φ) : ent x y g := by
  have hx := ((up.2.2.1.1 _).mp (up.2.2.2.1.output_mem_of_pairMember px)).1
  have hy := ((up.2.2.1.1 _).mp (up.2.2.2.1.output_mem_of_pairMember qy)).1
  obtain_dep ⟨u,xu⟩ := ag.total _ hx
  have hu := (ag.domain _ _ xu).2
  have test b (hb : M.mem b K₀) : ent u b V₀ ↔ ent y b V₀ := by
    obtain_dep ⟨a,ab⟩ := ag.onto _ hb
    exact (ag.order _ _ _ _ xu ab).symm.trans ((open_part_le Z up px (ag.domain _ _ ab).1).trans
      ((read _ _ ab).trans (open_part_le Z up qy hb).symm))
  have o := up.2.1.order
  exact o.antisymm u y hu hy ((test y hy).mpr (o.refl y hy)) ((test u hu).mp (o.refl u hu)) ▸ xu

include up in
theoremₛ completed_leg_motion (hi : M.mem i θ) (fi : ent i f F)
    (leg : CompletedLeg_d pairs θ E A X X₀ Φ i L)
    (motion : ThreadMotion_d pairs θ A X R K₀ V₀ F g) : Equivariant_d M L f g := by
  obtain_dep ⟨I,_,_,a,_,_,c⟩ := leg
  obtain_dep ⟨h,onX,_,ag,read⟩ := motion
  intro p q x y pq px qy
  obtain_dep ⟨u,pu,ux⟩ := (c _ _).mp px
  obtain_dep ⟨v,qv,vy⟩ := (c _ _).mp qy
  have uv := equivariant_leg Z onX hi fi a _ _ _ _ pq pu qv
  exact principal_motion Z up ag (fun _ _ => read _ _ _ _ uv) ux vy

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LimitAction_d / limitAction_m (w θ A X R K₀ V₀ S Λ G U) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Λ,S,G) ∧
    (∀ F g, entry_sat_l(F,g,Λ) ↔ F ∈ S ∧ threadMotion_sat_l(θ,A,X,R,K₀,V₀,F,g)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ autGroup_sat_l(K₀,V₀,G) ∧
    Support.action_sat_l(K₀,V₀,G,U) ∧
    ∀ x, x ∈ U ↔ x ∈ K₀ ∧ ∀ F g, entry_sat_l(F,g,Λ) → entry_sat_l(x,x,g)⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
