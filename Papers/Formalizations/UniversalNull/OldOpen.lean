import Formalizations.UniversalNull.CheckedOpen
import Formalizations.UniversalNull.CheckedBoolean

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
open Samples
local_alias "im" => image_member_l e inj full
include inj full
variable (oc : Cond_order_d M C S C) (ro : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) {B' T' : N₁.Domain}
    (reg : Regular_d N₁ (e C) (e S) B' T' (e z)) (big : BooleanZF.Cba_d target B' T' (e z))

include Z Z' ro reg in
theoremₛ old_member (hx : M.mem x A) : N₁.mem (e x) B' :=
  (reg.1 _).mpr (transfer_open Z Z' e inj full ((ro.1 _).mp hx))

include oc ro alg reg big in
theoremₛ old_complement (hx : M.mem x A) (neg : BooleanZF.Imp_d pairs A R x z y) :
    BooleanZF.Imp_d target B' T' (e x) (e z) (e y) := by
  have ord := image_cond_order_l kp Z'.1 e inj full oc
  have xx := old_member Z Z' e inj full ro reg hx
  obtain_dep ⟨Y,n⟩ := big.imp _ _ xx big.bot_mem
  have h := ropen_neg_values_l zf oc ro.1 ro.2.2 alg.toBoolean_d ro.2.1 hx neg
  have k := ropen_neg_values_l (ZFC.models_zf_l Z') ord reg.1 reg.2.2 big.toBoolean_d reg.2.1 xx n
  suffices Y = e y from this ▸ n
  apply Z'.1.eq_of_same_members
  intro u
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := (full _ _).mp ((k _).mp hu).1
    apply (im).mpr
    apply (h _).mpr
    exact ⟨hp,proper Z hp,fun q qp qx => ((k _).mp hu).2.2 _
      ((transfer_below Z Z' e inj full).mp qp) ((im).mpr qx)⟩
  intro hu
  obtain ⟨p,py,rfl⟩ := (full _ _).mp hu
  obtain ⟨hp,_,anti⟩ := (h _).mp py
  refine (k _).mpr ⟨(im).mpr hp,proper Z' ((im).mpr hp),?_⟩
  intro v vp vx
  obtain ⟨q,qx,rfl⟩ := (full _ _).mp vx
  exact anti _ ((transfer_below Z Z' e inj full).mpr vp) qx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
