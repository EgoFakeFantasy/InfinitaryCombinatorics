import Formalizations.UniversalNull.PullIntegral
import Formalizations.UniversalNull.PriceAgreement

/-! Invariance of the name implies invariance of every ground mean taken on the same panel. -/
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
open Samples.Disintegration RandomInput
variable (pan : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (truth : TruthDigits_d M w D R b t A B T)
    (price : Charge_d pairs w A E o σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (hom : Bh_d pairs A E o A E o h)
    (adj : NamedCompositeView Z (D := D) (V := R) b t h u)
    (agree : ∀ x, M.mem x A → PriceAgreement Z (D := D) (R := R) b t u x)

include ord reg hb top nt nu truth onto hom adj agree in
theoremₛ invariant_marks (xy : ent x y h) : MarkAgreement_d M w T x T y := by
  rintro n hn i hi j hj X Y mx my ⟨p,px,py⟩
  have hx := hom.function.input_mem_of_pairMember xy
  have hy := hom.function.output_mem_of_pairMember xy
  have hp := (((reg.1 _).mp (mark_mem truth.1 hx hn hi mx)).1 _ px).1
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := R) (z := D) (U := Γ) nu.1
  obtain_dep ⟨r,xr,ni⟩ := (read_true_digit Z ord gs hb top truth e chk inj all va hx hn hi mx).mpr ⟨p,gp,px⟩
  obtain_dep ⟨s,ys,nj⟩ := (read_true_digit Z ord gs hb top truth e chk inj all va hy hn hj my).mpr ⟨p,gp,py⟩
  have co := adj Γ gs e chk inj all a d va vd
  have xs := (co _ _).mpr ⟨e y,(image_entry_iff_l e inj all (KP.exists_pair kp) (ezD gs).1 _ _ _).mp xy,ys⟩
  have eq := agree _ hx Γ gs e chk inj all a d va vd r s xr xs
  exact ⟨fun _ h => (eq.1 _ _ _ ni nj _ ((image_member_l e inj all).mpr h)).imp
    (image_member_l e inj all).mp (fun h => inj h),
    fun _ h => (eq.2 _ _ _ nj ni _ ((image_member_l e inj all).mpr h)).imp
      (image_member_l e inj all).mp (fun h => inj h)⟩

include hw ord reg hb top nt nu truth onto hom adj agree pan tr ultra mix price in
theoremₛ invariant_means : Marginal_d M h σ σ := by
  intro x y r s xy xr ys
  obtain_dep ⟨f,p,a,mp,rp⟩ := mix x r xr
  obtain_dep ⟨g,q,b,mq,sq⟩ := mix y s ys
  have ok := invariant_marks Z ord reg enum onto hb top nt nu truth hom adj agree xy
  have pq := agrees_mean Z hw reg ok pan tr ultra a b mp mq
  have hp := mean_real Z hw tr a.1 mp
  have hq := mean_real Z hw tr b.1 mq
  have hr := (price.2.1 _ _ xr).1
  have hs := (price.2.1 _ _ ys).1
  exact eq_chain Z hw hr hq hs (eq_chain Z hw hr hp hq rp pq) ⟨sq.2,sq.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
