import Formalizations.UniversalNull.StateCode
import Formalizations.UniversalNull.TableSupport

/-! A regular-open table for a named state, with its exact digit readings in all generic extensions. -/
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
variable (reg : Regular_d M D V B S z) (nt : NamedCharge_d M w D V b A R o t)
    (tab : Table_d M w A B T) (enum : Nat → M.Domain) (onto : Function.Surjective enum)

def StateDigits (b t w A T : M.Domain) : Prop :=
  ∀ Ω, ∀ gs : Generic_d M D V D Ω, ∃ (e : M.Domain → (atD Ω).Domain) (H K : (atD Ω).Domain),
    chkD Ω e ∧ Function.Injective e ∧
      (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) ∧
      valD Ω t H ∧ StateCode_d (interp (ezD gs)) K H (e w) (e A) ∧ ReadsAt (ezD gs) e w A T Ω K

include od hb top reg nt in
theoremₛ state_digits : ∃ T, Table_d M w A B T ∧ StateDigits Z od b t w A T := by
  obtain_dep ⟨u,nu,code⟩ := choose_code Z od hb top nt
  obtainₛ E,pw := ⟪w × w⟫ using pairs
  obtainₛ I,pe := ⟪A × E⟫ using pairs
  obtain_dep ⟨T,graph⟩ := truth_in_model Z D V b u I od hb nu
  refine ⟨T,make_table Z pw pe reg graph,?_⟩
  intro Ω gs
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨K,vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
  refine ⟨e,H,K,chk,inj,full,vh,code Ω gs e chk H K vh vk,graph_reads (ezD gs) e inj full ?_⟩
  obtain_dep ⟨_,_,_,cells⟩ := graph
  intro x W xw
  obtain_dep ⟨_,C,one,hit⟩ := cells x W xw
  apply (hit.value_l zf od gs gb vk e full chk).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩

include hb top reg nt in
theoremₛ state_realizations (digits : StateDigits Z od b t w A T) :
    Realizations Z D V w A R o z T := by
  intro Ω gs
  obtain_dep ⟨e,H,K,chk,inj,full,vh,code,read⟩ := digits Ω gs
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  refine ⟨ezD gs,e,Γ,K,inj,full,gname_value_l zf od gs ng vg e chk,?_,read⟩
  apply charge_law (ezD gs) (read_charge Z od gs hb top e chk nt vh) code
  intro y hy
  obtain_dep ⟨a,ha,_⟩ := (full _ _).mp hy
  exact reg.2.1 _ ha

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
