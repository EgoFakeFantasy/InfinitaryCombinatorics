import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.CrossPrice

/-! Cross-price agreement bounds the discrepancy of any two digit tables for the names. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open Compression Samples.Disintegration RandomInput
variable (nc : NamedCharge_d M w D R b C L c v)
    (ta : TruthDigits_d M w D R b t A B T)
    (tb : TruthDigits_d M w D R b v C B U) (hy : M.mem y C)



include ord hb top nc in
theoremₛ cross_along (ag : NamedAgreement_d M D R b t h v) (xy : ent x y h) :
    CrossAgreement Z (D := D) (R := R) b t v x y := by
  intro Γ gs e chk inj all H K vh vk r s xr ys
  obtain_dep ⟨l,yl,eq⟩ := read_agreement Z ord hb top ag _ gs e chk inj all _ _ vh vk _ _ _
    ((image_entry_iff_l e inj all (KP.exists_pair kp) (ezD gs).1 _ _ _).mp xy) xr
  exact (read_charge Z ord gs hb top e chk nc vk).1.choose_spec.2.1.2 _ _ _ yl ys ▸ eq

include Z hx hy ord reg onto hb top nt nc ta tb in
theoremₛ marks_from_cross (ag : CrossAgreement Z (D := D) (R := R) b t v x y) :
    MarkAgreement_d M w T x U y := by
  rintro n hn i hi j hj X Y mx my ⟨p,px,py⟩
  have hp := (((reg.1 _).mp (mark_mem ta.1 hx hn hi mx)).1 _ px).1
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (Insertion.proper Z hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := R) (z := D) (U := Γ) nc.1
  obtain_dep ⟨r,xr,ni⟩ := (read_true_digit Z ord gs hb top ta e chk inj all va hx hn hi mx).mpr ⟨p,gp,px⟩
  obtain_dep ⟨s,ys,nj⟩ := (read_true_digit Z ord gs hb top tb e chk inj all vd hy hn hj my).mpr ⟨p,gp,py⟩
  have eq := ag Γ gs e chk inj all a d va vd r s xr ys
  exact ⟨fun _ h => (eq.1 _ _ _ ni nj _ ((image_member_l e inj all).mpr h)).imp
    (image_member_l e inj all).mp (fun h => inj h),
    fun _ h => (eq.2 _ _ _ nj ni _ ((image_member_l e inj all).mpr h)).imp
      (image_member_l e inj all).mp (fun h => inj h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
