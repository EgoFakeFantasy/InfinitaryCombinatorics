import Formalizations.UniversalNull.PointCharge
import Formalizations.UniversalNull.PullbackState
import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.CheckedBoolean

/-! In each generic extension the generic itself is the identity pullback state on the checked algebra. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs B S z)
    (pos : PositiveCarrier_d pairs B S z D V b)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

include hw alg pos in
theoremₛ generic_point {Ω : M.Domain → Prop} (gs : Generic_d M D V D Ω)
    {N₁ : Structure.{u}} (zz : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ x y, N₁.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {G : N₁.Domain} (trace : ∀ x, N₁.mem x G ↔ ∃ p, Ω p ∧ e p = x) :
    ∃ t, PointCharge_d (interp zz) t G (e w) (e B) (e S) (e z) := by
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have ba := checked_boolean Z zz e inj full alg.toBoolean_d
  apply point_charge zz nat ((boolean_iff zz).mp ba)
  obtain_dep ⟨F,iso,idF⟩ := complete_identity Z alg
  have fix x hx := (idF x x).mpr ⟨hx,rfl⟩
  have agree : Birth.Agreement_d pairs B S B S z B B F := by
    refine ⟨iso.function,fix _ alg.bot_mem,?_,?_,fix,fix⟩
    · intro x y m i j k xi yj mk meet
      rw [((idF _ _).mp xi).2,((idF _ _).mp yj).2,((idF _ _).mp mk).2]
      exact meet
    intro x n i j xi nj neg
    rw [((idF _ _).mp xi).2,((idF _ _).mp nj).2]
    exact neg
  apply preimage_state Z zz e inj full trace alg alg pos.1 gs agree
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) zz.1
  intro v
  constructor
  · intro hv
    obtain_dep ⟨p,gp,rfl⟩ := (trace _).mp hv
    have hp := (old_hit pos.1 gs gp).1
    exact ⟨(full _ _).mpr ⟨p,hp,rfl⟩,e p,hv,(edge _ _ _).mp (fix _ hp)⟩
  rintro ⟨bq,u,gu,vu⟩
  obtain_dep ⟨p,_,rfl⟩ := (full _ _).mp bq
  obtain_dep ⟨q,_,rfl⟩ := (trace _).mp gu
  exact ((idF p q).mp ((edge _ _ _).mpr vu)).2 ▸ gu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
