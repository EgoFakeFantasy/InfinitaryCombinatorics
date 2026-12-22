import Formalizations.UniversalNull.Recompletion
import Formalizations.UniversalNull.WeakExtension
import Formalizations.UniversalNull.CheckedExtension

/-! A state on the checked algebra may be new and have a nontrivial null ideal. Extend it to the full new completion while retaining its values on every checked open. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (ord : Cond_order_d M B R B)
    (hb : M.mem b B) (base : Regular_d M B R K H z)
    (alg : BooleanZF.Cba_d pairs K H z)
    {K' H' σ' : N₁.Domain}
    (base' : Regular_d N₁ (ι B) (ι R) K' H' (ι z))
    (alg' : BooleanZF.Cba_d target K' H' (ι z))
    (charge : Charge_d target (ι w) (ι K) (ι H) (ι z) σ')

include Z Z' inj full ord hb base alg hw base' alg' charge in
theoremₛ weak_recompletion :
    ∃ τ, Charge_d target (ι w) K' H' (ι z) τ ∧
      ∀ x r s, Entry_d N₁ x r σ' → Entry_d N₁ x s τ → ValueEq_d N₁ r s := by
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨h,inc,id,_⟩ := open_inclusion Z Z' ι inj full ord base alg base' alg'
  have ht := (base'.1 _).mpr (full_open Z' (ι B) (ι R))
  have roof Y (hy : N₁.mem Y K') := (base'.2.2 Y _).mpr
    ⟨hy,ht,fun _ h => (((base'.1 _).mp hy).1 _ h).1⟩
  let U := ι B
  obtainₛ L,one := ⟪{U}⟫
  have up : Base_d N₁ K' H' (ι z) L := by
    have here := (one U).mpr rfl
    refine ⟨fun _ h => ((one _).mp h).symm ▸ ht,?_,⟨U,here⟩,?_⟩
    · intro h
      exact base'.2.1 (ι b) (((one _).mp h).symm ▸ (show N₁.mem (ι b) U from (im).mpr hb))
    intro x hx y hy
    exact ⟨U,here,((one _).mp hx).symm ▸ roof _ ht,((one _).mp hy).symm ▸ roof _ ht⟩
  have compat : ∀ x y, Entry_d N₁ x y h → ChargeHit_d N₁ σ' x → ∀ d, N₁.mem d L →
      ∀ m, BooleanZF.Meet_d target K' H' y d m → m ≠ ι z := by
    rintro x y xy ⟨r,xr,n,k,nk,a,ak⟩ d hd m mt rfl
    have hy := inc.1.1.output_mem_of_pairMember xy
    have yd : Entry_d N₁ y d H' := ((one _).mp hd).symm ▸ roof _ hy
    have yz := (mt.2 y hy).mpr ⟨alg'.order.refl _ hy,yd⟩
    have eq := alg'.order.antisymm _ _ hy alg'.bot_mem yz (alg'.bot_le _ hy)
    have xz := inc.1.2 x (ι z) (ι z) (eq ▸ xy) inc.2.1
    exact (charge.2.1 _ _ xr).2.1 xz _ _ nk a ak
  obtain_dep ⟨τ,pt,agree,_⟩ := extend_charge_over Z' hn ((boolean_iff Z').mp
    (transfer_finite_boolean Z Z' ι inj full alg))
    alg'.toBoolean_d inc charge up compat
  obtain_dep ⟨_,_,ff⟩ := charge.1
  obtain_dep ⟨_,_,ft⟩ := pt.1
  refine ⟨τ,pt,?_⟩
  intro x r s xr xs
  obtain_dep ⟨a,xa,eq⟩ := agree _ _ _ (id x (ff.input_mem_of_pairMember xr)) xr
  exact ft.1.2 _ _ _ xa xs ▸ eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
