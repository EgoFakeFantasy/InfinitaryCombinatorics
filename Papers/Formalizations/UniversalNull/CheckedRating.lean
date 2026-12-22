import Formalizations.UniversalNull.CheckedExtension
import Formalizations.UniversalNull.CheckedMarks
import Formalizations.UniversalNull.CheckedPrice
import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.ForceCharge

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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (reg : Forest.Regular_d M D R B S z) (alg : Cba_d pairs B S z)
    (nt : NamedCharge_d M w D R b A E o t)
    (truth : TruthDigits_d M w D R b t A B T)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "bt" => (im).mpr hb
local_alias "high" => checked_roof Z Z' ι inj full top
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι D) (ι R) (ι D) Ξ)
local_alias "Old" => extension_l M zf D R D (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι D) (ι R) (ι D) Ξ
local_alias "qv" => Qval_d M D R D (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι D) (ι R) (ι D) Ξ
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg

include Z Z' inj full

include top in
theoremₛ checked_roof : ∀ p, N₁.mem p (ι D) → Entry_d N₁ p (ι b) (ι R) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := (full _ _).mp hp
  exact (edge _ _ _).mp (top _ hx)

include ord gg hb top in
theoremₛ checked_square (e' : N₁.Domain → (New).Domain)
    (ce' : ∀ x t, Check_d N₁ (ι b) x t → qv' t (e' x)) :
    ∃ e : M.Domain → (Old).Domain, (∀ x t, Check_d M b x t → qv t (e x)) ∧
      Function.Injective e ∧ (∀ x y, (Old).mem y (e x) ↔ ∃ v, M.mem v x ∧ e v = y) ∧
    ∃ j : (Old).Domain → (New).Domain, Function.Injective j ∧
      (∀ a v, (New).mem v (j a) ↔ ∃ x, (Old).mem x a ∧ j x = v) ∧
      (∀ s a, qv s a → qv' (ι s) (j a)) ∧ ∀ x, j (e x) = e' (ι x) := by
  obtain_dep ⟨p,gp⟩ := (gs).inhabited
  have gb := (gs).upward _ _ gp hb (top _ ((gs).proper _ gp).1)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨j,ji,jf,jv⟩ := checked_extension Z Z' ι inj full ord gg
  refine ⟨e,ce,ei,ef,j,ji,jf,jv,?_⟩
  intro x
  obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M zf hb x
  exact qval_unique_l (jv _ _ (ce _ _ cu)) (ce' _ _ (image_check_l ι inj full kp Z'.1 cu))

include hw ord hb top nt onto in
theoremₛ checked_state : NamedCharge_d N₁ (ι w) (ι D) (ι R) (ι b) (ι A) (ι E) (ι o) (ι t) := by
  apply force_charge Z' ordN bt high seq onto (checked_name Z Z' ι inj full nt.1)
  intro Γ g e' ce' _ _ v vv
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,jv,comm⟩ := checked_square Z Z' ι inj full ord hb top g e' ce'
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := fun p => Γ (ι p)) nt.1
  have small := old_generic Z Z' ι inj full g
  have p := read_charge Z ord small hb top e ce nt vu
  have n := image_omega_kp_l e ei ef zf (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l ord Z small))) hw
  have big := transfer_charge (preserves_zfc_l ord Z small) (preserves_zfc_l ordN Z' g) j ji jf n p
  rw [qval_unique_l (jv _ _ vu) vv,comm,comm,comm,comm] at big
  exact big

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
