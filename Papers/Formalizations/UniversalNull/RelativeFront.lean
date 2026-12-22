import Formalizations.UniversalNull.AcceptedDense
import Formalizations.UniversalNull.QuotientVotes
import Formalizations.UniversalNull.FrontRectangle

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
open Forest RandomInput
variable {N₀ N₁ : Structure.{u}} (z₀ : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y)
    {Γ Δ : M.Domain → Prop} {P' X' Q' V' H' K' D' J' : N₀.Domain}
    (live : ∀ y, N₀.mem y Q' ↔ ∃ p, M.mem p s ∧ Accepted M G Γ p ∧ ι p = y)
    (ord : Cond_order_d N₀ Q' V' Q') (hb : N₀.mem (ι b) Q')
    (le : ∀ p q, N₀.mem (ι p) Q' → N₀.mem (ι q) Q' → (Entry_d N₀ (ι p) (ι q) V' ↔ ent p q R))
    (pw : N₀.IsPowerSetOf P' (ι w))
    (sys : System_d (pairing z₀) (ι w) P' X' Q' V' (ι b) D' J')
    (hk : M.mem k w) {Ω : N₀.Domain → Prop} (gen : Generic_d N₀ D' J' D' Ω)
    (seen : ∀ x, M.mem x P → ∀ p, M.mem p s →
      (Seen M μ x p Δ ↔ ∃ a, Ω a ∧ Label_d N₀ a (ι k) (ι x) (ι p)))
local_alias "im" => image_member_l ι inj all

open Guardrail.Prediction

def SeenFront (M : Structure.{u}) (w P μ s E : M.Domain) (Δ : M.Domain → Prop) : Prop :=
  ∃ m, M.mem m w ∧ ∀ x, M.mem x P → ∃ a, M.mem a s ∧ M.mem a E ∧
    ∀ y, M.mem y P → Agree_d M m x y → Seen M μ y a Δ

include Z hw py inj all live ord hb le pw sys hk gen seen in
theoremₛ relative_front (good : AcceptsDense M s R G Γ) (dense : DenseLabels_d M s R E) :
    SeenFront M w P μ s E Δ := by
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l z₀)) hw
  have dense' := transfer_dense ι inj all good dense live le
  obtain_dep ⟨p,gp,front⟩ := generic_front z₀ nat sys ((im).mpr hk) ord hb gen dense'
  obtain_dep ⟨fp,m',hm',level⟩ := (sys.2.1 p).mp (gen.proper _ gp).1
  obtain_dep ⟨m,hm,rfl⟩ := (all w m').mp hm'
  refine ⟨m,hm,?_⟩
  intro x hx
  have hx' := old_input py ι inj all pw hx
  obtain_dep ⟨a',ha',lab⟩ := lookup z₀ sys.1 fp ((im).mpr hk) hx'
  obtain_dep ⟨a,ha,_,rfl⟩ := (live _).mp ha'
  refine ⟨a,ha,(im).mp (front _ hx' _ lab),?_⟩
  intro y hy xy
  exact (seen _ hy _ ha).mpr ⟨p,gp,level.2 _ ((im).mpr hk) _ hx' _
    (old_input py ι inj all pw hy) ((old_agree ι inj all).mpr xy) _ lab⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
