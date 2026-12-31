import Formalizations.UniversalNull.DenseForward
import Formalizations.UniversalNull.RatePullback
import Formalizations.UniversalNull.RowLift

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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω
variable (od : Cond_order_d M D V D) (ou : Cond_order_d M U T U)
    (low : Dmap_d U T U D V D k)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
    (push : ∀ i, Ω i ↔ M.mem i D ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i V)
open Samples
variable (test : TestsRows M D V f S h k H) (fh : fn h C A)
    (dst : ∀ v, N₁.mem v Q' ↔ ∃ x, M.mem x A ∧ accept x ∧ e x = v)
    (oq : Cond_order_d N₁ Q' R' Q')
    (res : Restricted_d N₁ Q' (e R) R')
    (live : ∀ v, N₁.mem v P' ↔ ∃ x, SurvivesRows M C S H Γ x ∧ e x = v)
    {K' H' : N₁.Domain}
    (rate : RatedOn_d target (e w) P' (e S) H')
    (ag : Agrees_d N₁ K' (e J) H')
    (comp : Composite_d M J h I)

include Z' inj full oa oc pr gen map od low gg push test fh dst oq res live rate ag comp in
theoremₛ raw_rate :
    ∃ N, RatedOn_d target (e w) Q' (e R) N ∧ Agrees_d N₁ K' (e I) N := by
  have src v := (live v).trans (survivors Z e pr gen map od low gg push test v)
  obtain_dep ⟨V',cut,small,price⟩ := rate
  obtain_dep ⟨G,dm,law⟩ := live_restriction Z Z' e inj full oa oc pr gen map src dst
    (mask_order Z Z' e inj full cut) (mask_order Z Z' e inj full res) fh
  obtain_dep ⟨N,nt,same⟩ := push_rating Z' small oq dm price
  refine ⟨N,⟨R',res,oq,nt⟩,?_⟩
  intro p y r py rp
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full py
  obtain_dep ⟨x,ax,xb⟩ := (comp _ _).mp ab
  obtain_dep ⟨s,xs,val⟩ := ag _ _ _ ((edge _ _ _).mp ax) rp
  have match' := (law _ _).mpr ⟨rated_input Z' price xs,(edge _ _ _).mp xb⟩
  exact ⟨s,(same _ _ match' _).mp xs,val⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
