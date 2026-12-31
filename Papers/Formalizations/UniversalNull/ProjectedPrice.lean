import Formalizations.UniversalNull.ProjectionExtension
import Formalizations.UniversalNull.OldRestriction
import Formalizations.UniversalNull.Recompletion
import Formalizations.UniversalNull.FibreRead

/-! The smaller quotient remains priced after a further extension of the base. -/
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

include hw od oc pr hb top in
theoremₛ projected_price (fa : Fa_d pairs w D V b C S f)
    (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ) (gc : Ξ c)
    (e : M.Domain → (extension_l M zf U T U Ξ).Domain)
    (ce : ∀ x t, Check_d M c x t → Qval_d M U T U Ξ t (e x))
    {Y' : (extension_l M zf U T U Ξ).Domain}
    (src : ∀ y, (extension_l M zf U T U Ξ).mem y Y' ↔
      ∃ p, M.mem p C ∧ Accepted M f (projected M D V g Ξ) p ∧ e p = y) :
    ∃ S', Restricted_d (extension_l M zf U T U Ξ) Y' (e S) S' ∧
      Cond_order_d (extension_l M zf U T U Ξ) Y' S' Y' ∧
      OrderPrice_d (interp (preserves_zfc_l ou Z gg)) (e w) Y' S' := by
  let Γ := projected M D V g Ξ
  have gs : Generic_d M D V D Γ := project_generic Z od right gg
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨j,cj,all,inj⟩ := check_map_l od zf gs gb
  obtain_dep ⟨m,mi,full,same⟩ := projected_extension Z od ou right hb top gg gc j cj e ce
  have jz := preserves_zfc_l od Z gs
  have ez := preserves_zfc_l ou Z gg
  obtain_dep ⟨t,nt⟩ := gname_exists_l zf hb
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Γ) nt.1
  have trace := gname_value_l zf od gs nt vg j cj
  obtain_dep ⟨Y,read⟩ := quotient_domain Z jz j inj all trace C f
  have sub : (atD Γ).MemberSubset Y (j C) := by
    intro y hy
    obtain_dep ⟨x,hx,_,rfl⟩ := (read _).mp hy
    exact (image_member_l j inj all).mpr hx
  have ord := image_cond_order_l kp jz.1 j inj all oc
  obtain_dep ⟨R',res,small⟩ := suborder jz ord sub
  have edge := image_entry_iff_l j inj all (KP.exists_pair kp) jz.1
  have op x y (hx : (atD Γ).mem (j x) Y) (hy : (atD Γ).mem (j y) Y) :
      Entry_d (atD Γ) (j x) (j y) R' ↔ ent x y S :=
    (res _ _).trans ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hx,hy,(edge _ _ _).mp h⟩⟩
  have price := read_paid Z od oc pr gs hb top fa j cj inj all read op small
  have eq : m Y = Y' := by
    apply ez.1.eq_of_same_members
    intro y
    refine (full _ _).trans (Iff.trans ?_ (src _).symm)
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain_dep ⟨x,hx,ax,rfl⟩ := (read _).mp ha
      exact ⟨x,hx,ax,(same x).symm⟩
    rintro ⟨x,hx,ax,rfl⟩
    exact ⟨j x,(read _).mpr ⟨x,hx,ax,rfl⟩,same x⟩
  subst Y'
  have nat := image_omega_kp_l j inj all zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  refine ⟨m R',?_,image_cond_order_l (ZF.modelsKP (ZFC.models_zf_l jz)) ez.1 m mi full small,?_⟩
  · rw [← same S]
    exact transfer_restriction jz ez m mi full res
  rw [← same w]
  exact order_price_up jz nat ez m mi full small price

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
