import Formalizations.UniversalNull.RelativeIso
import Formalizations.UniversalNull.FibreRecovery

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
variable {Γ : M.Domain → Prop} (gc : Generic_d M C S C Γ)
    (proj : projected M D V f Γ = Ω)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC)
    (m : (atD Ω).Domain → N₁.Domain) (mi : Function.Injective m)
    (mf : ∀ x v, N₁.mem v (m x) ↔ ∃ y, (atD Ω).mem y x ∧ m y = v)
    (ι : M.Domain → N₁.Domain) (same : ∀ p, m (e p) = ι p)
    (iso : Miso_over_d (extension_l M zf C S C Γ) N₁ (Gval_d M C S C Γ) (fun p v => ι p = v))

include od oc pr gen hb top chk inj full src op small gc proj hc high enum onto Z' mi mf same iso in
theoremₛ factor_over :
    ∃ Ξ, Generic_d (atD Ω) P' S' P' Ξ ∧ (∀ p, Ξ (e p) ↔ Γ p) ∧
      Miso_over_d (extension_l (atD Ω) (preserves_zf_l od zf gen) P' S' P' Ξ) N₁
        (Gval_d (atD Ω) P' S' P' Ξ) (fun x y => m x = y) := by
  obtain_dep ⟨Ξ,gg,eq⟩ := fibre_recovery Z od oc pr gen hb top e chk inj full src op
    gc proj hc high enum onto
  have ext := (fibre_extension Z od oc pr gen hb top e chk inj full src op small gg enum onto).2
  have recovered : (fun p => Ξ (e p)) = Γ := funext fun p => propext (eq p)
  rw [recovered] at ext
  refine ⟨Ξ,gg,eq,relative_iso Z od gen hb e chk inj full Z' m mi mf small gg ?_⟩
  have agree : (fun p y => m (e p) = y) = (fun p y => ι p = y) := by
    funext p y
    rw [same]
  rw [agree]
  exact ext.symm_l.trans_l iso

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
