import Formalizations.UniversalNull.LegMotion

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
variable (gens : ∀ F, M.mem F S → ChainAut_d pairs θ E A F)
    (act : LimitAction_d pairs w θ A X R K₀ V₀ S Λ G U)

include hw line high up gens in
theoremₛ limit_action (small : card S w) :
    ∃ Λ G U, LimitAction_d pairs w θ A X R K₀ V₀ S Λ G U := by
  obtainₛ Q,img,Λ,ff,read := ⟪F ∈ S ↦ g | threadMotion_sat_l(θ,A,X,R,K₀,V₀,F,g)⟫ using pairs
  case total =>
    intro F hf
    exact thread_motion Z line high up (gens _ hf)
  case unique =>
    intro F hf g k a d
    exact motion_unique Z high up (gens _ hf) a d
  have ran : ∀ g, M.mem g Q ↔ ∃ F, ent F g Λ := by
    intro g
    exact (img _).trans (exists_congr fun F => (read _ _).symm)
  have acts g (hg : M.mem g Q) : Aut_d M K₀ V₀ K₀ g := by
    obtain_dep ⟨_,_,_,_,_,ag,_⟩ := (img g).mp hg
    exact ag
  obtain_dep ⟨G,sg,sub,group,keep⟩ := countable_group Z hw
    (CantorMass.trans Z (family_size Z ff ran) small) acts
  obtainₛ U,cut := ⟪x ∈ K₀ | ∀ g ∈ G, entry_sat_l(x,x,g)⟫
  have fl : fn Λ S G := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro F hf
    obtain_dep ⟨g,hg,fg⟩ := ff.2.2 _ hf
    exact ⟨g,sub _ hg,fg⟩
  refine ⟨Λ,G,U,fl,read,sg,group,action_of_group Z group cut,fun x => (cut x).trans ?_⟩
  constructor
  · exact fun ⟨hx,h⟩ => ⟨hx,fun _ g fg => h g (fl.output_mem_of_pairMember fg)⟩
  rintro ⟨hx,h⟩
  refine ⟨hx,fun g hg => keep _ hg _ hx ?_⟩
  intro v hv
  obtain_dep ⟨F,fv⟩ := (ran v).mp hv
  exact h _ _ fv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
