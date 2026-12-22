import Formalizations.UniversalNull.EvaluationRigidity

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
variable (j : M.Domain → (atD Ω).Domain) (chk : chkD Ω j) (ji : Function.Injective j)
    (jf : ∀ x v, (atD Ω).mem v (j x) ↔ ∃ y, M.mem y x ∧ j y = v)
    {N₁ : Structure.{u}} (Z' : N₁.Models ZFC)
    (m : (atD Ω).Domain → N₁.Domain) (mi : Function.Injective m)
    (mf : ∀ x v, N₁.mem v (m x) ↔ ∃ y, (atD Ω).mem y x ∧ m y = v)
    {U' T' : (atD Ω).Domain} (ou : Cond_order_d (atD Ω) U' T' U')
    {Γ : (atD Ω).Domain → Prop} (gg : Generic_d (atD Ω) U' T' U' Γ)
local_alias "ng" => ZFC.models_zf_l (ezD gen)
local_alias "nu" => extension_l (atD Ω) ng U' T' U' Γ
local_alias "gr" => Gval_d (atD Ω) U' T' U' Γ

include od hb chk ji jf Z' mi mf ou gg in
theoremₛ relative_iso
    (iso : Miso_over_d nu N₁ (fun p => gr (j p)) (fun p y => m (j p) = y)) :
    Miso_over_d nu N₁ gr (fun p y => m p = y) := by
  obtain_dep ⟨f,rel,fi,fo,old⟩ := iso
  obtain_dep ⟨c,gc⟩ := gg.inhabited
  obtain_dep ⟨k,ck,full,ki⟩ := check_map_l ou ng gg gc
  have checks := gval_check_map_l ou ng gg gc k ck
  have q x v : N₁.mem v (f (k x)) ↔ ∃ y, (atD Ω).mem y x ∧ f (k y) = v := by
    obtain_dep ⟨u,rfl⟩ := fo v
    exact (rel _ _).symm.trans ((full _ _).trans (exists_congr fun _ => and_congr Iff.rfl fi.eq_iff.symm))
  have same x := (old x _).mp ((checks _ _).mpr rfl)
  have agree := extension_rigidity Z od gen hb j chk ji jf Z' m (fun x => f (k x))
    mi (fi.comp ki) mf q same
  refine ⟨f,rel,fi,fo,fun p y => (checks p y).trans ?_⟩
  change k p = y ↔ m p = f y
  rw [agree p]
  exact fi.eq_iff.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
