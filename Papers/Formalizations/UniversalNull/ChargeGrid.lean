import Formalizations.UniversalNull.ChargeDetection
import Formalizations.UniversalNull.OrbitGrid
import Formalizations.UniversalNull.ChargeLocus

/-! Detect the surviving positive part in every extension, then pass to the regular open quotient. -/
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
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
variable (op : Cond_order_d M P W P)
    (left : Projection_d pairs C S P W f) (right : Projection_d pairs D V P W g)
    (fan : MovingOver_d pairs w D V b g W G)
    (cover : ChargeCover_d pairs w D V b A R z C W f g N)
    (pool : ∀ u, M.mem u H ↔ ∃ t, M.mem t N ∧ ∃ l, M.mem l G ∧ Nmap_d M l t u)
local_alias "yes" => Accepted M f (projected M P W g Ω)
local_alias "acts" => fan.2.2.1
local_alias "rated" => cover.2.2.1
variable (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)

include hw od hb top op left right fan cover alg part in
theoremₛ charge_grid (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (grid : Grid_d M C S D V f g X T) (ph : Projection_d pairs X T D V h)
    (co : ∀ x d, ent x d h ↔ M.mem x X ∧ ∃ p, KPair_d M x p d) :
    Fa_d pairs w D V b X T h := by
  have oc := part_order Z alg (fun _ h => h) part
  apply force_paid Z od (Insertion.order Z grid oc od) ph hb top enum onto
  intro Ω gen e ce inj full Γ trace
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨X',T',Y',F',src,res,ox,dst,_,dense⟩ :=
    grid_fibre_map Z ez e inj full op oc od left right grid co gen trace
  obtain_dep ⟨K,det⟩ := translated_detection Z hw od gen hb top e ce inj full op left right fan cover alg part dst
  obtain_dep ⟨S',rel,oy⟩ := mask_suborder Z ez e inj full oc dst
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have rel' : Restricted_d (atD Ω) Y' (e R) S' := by
    intro x y
    rw [rel x y]
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hy
    obtain_dep ⟨p,hp,_,rfl⟩ := (dst _).mp hx
    obtain_dep ⟨q,hq,_,rfl⟩ := (dst _).mp hy
    exact (edge _ _ _).symm.trans (((part.2 _ _).trans ⟨fun h => h.2.2,fun h => ⟨hp,hq,h⟩⟩).trans (edge _ _ _))
  have fa := (boolean_iff ez).mp (transfer_finite_boolean Z ez e inj full alg)
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have price := price_support ez hw' fa rel' oy det
  exact ⟨X',T',src,mask_order Z ez e inj full res,ox,(price_by_dense ez ox oy (dense _ rel)).mpr price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
