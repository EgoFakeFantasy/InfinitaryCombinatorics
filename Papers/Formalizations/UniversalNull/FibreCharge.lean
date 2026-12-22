import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.StateImage
import Formalizations.UniversalNull.PoolView
import Formalizations.UniversalNull.FibreInside

/-! The quotient reads the same state name. For all its generics the two evaluations agree on every positive event. -/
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
    {Ξ : (atD Ω).Domain → Prop} (gg : Generic_d (atD Ω) P' S' P' Ξ)
local_alias "atP" => extension_l (atD Ω) (preserves_zf_l od zf gen) P' S' P' Ξ
open Samples Samples.Pricing
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "ez'" => preserves_zfc_l small ez gg
local_alias "itp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "oldG" => fun p => Ξ (e p)
local_alias "en" => Entry_d (atD Ω)
variable (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (nt : NamedCharge_d M w C S c A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {H' t' : (atD Ω).Domain}
    (view : PoolView Z ez e C S E P' S' H') (row : en (e t) t' H')

include oc small gg hc high nt view row in
theoremₛ pool_charge (j : (atD Ω).Domain → (atP).Domain)
    (cj : ∀ x s, Check_d (atD Ω) (e c) x s → Qval_d (atD Ω) P' S' P' Ξ s (j x))
    (u : (atP).Domain) (vu : Qval_d (atD Ω) P' S' P' Ξ t' u) :
    Charge_d (itp ez') (j (e w)) (j (e A)) (j (e R)) (j (e z)) u ∧
      ∀ x, ChargeHit_d atP u (j (e x)) ↔ ∃ p, Ξ (e p) ∧ ChargeAt_d M C S c t x p := by
  obtain_dep ⟨gc,m,rel,_,mo,base,vals⟩ := view.2.2.2 Ξ gg
  obtain_dep ⟨p,gp⟩ := gc.inhabited
  have gc' := gc.upward _ _ gp hc (high _ (gc.proper _ gp).1)
  have ge : Ξ (e c) := gc'
  obtain_dep ⟨i,ci,_,_⟩ := check_map_l oc zf gc gc'
  have same x : j (e x) = m (i x) := (gval_check_map_l small (ZFC.models_zf_l ez) gg ge j cj _ _).mp
    ((base _ _).mp ((gval_check_map_l oc zf gc gc' i ci _ _).mpr rfl))
  obtain_dep ⟨v,vh⟩ := name_value_l (R := S) (z := C) (U := oldG) nt.1
  have eq := qval_unique_l vu (vals _ _ _ vh row)
  subst u
  have srcZ := preserves_zfc_l oc Z gc
  refine ⟨?_,?_⟩
  · rw [same,same,same,same]
    exact charge_image srcZ ez' m mo rel (read_charge Z oc gc hc high i ci nt vh)
  intro x
  rw [same]
  exact (charge_hit_image srcZ ez' m mo rel).symm.trans
    (charge_hit_truth Z oc gc hc i ci x vh).symm

include oc pr src op small hc high nt onto view row in
theoremₛ fibre_charge :
    NamedCharge_d (atD Ω) (e w) P' S' (e c) (e A) (e R) (e z) t' := by
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  obtain ⟨hc',high'⟩ := quotient_top Z pr gen e src op hc high
  apply force_charge ez small hc' high' lst all (view.2.1 _ _ row)
  intro Ξ gg j cj _ _ u vu
  exact (pool_charge Z od oc gen e small gg hc high nt view row j cj u vu).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
