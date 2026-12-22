import Formalizations.UniversalNull.LocalRise
import Formalizations.UniversalNull.AccurateMarks

/-! A continuous name supplies the local estimate. Only two digits are decided below the original condition, one for the supremum and one for a member. -/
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
open RandomInput Compression
variable (truth : TruthDigits_d M w D R b t A B T)
    (ct : ContinuousName Z ord w b A E t)

include Z hw in
theoremₛ mark_estimate (ch : Charge_d pairs w A E o σ) (pays : PaysMarks_d M w T p σ)
    (xr : ent x r σ) (m k : Mesh Z hw) (mark : Mark_d M T x m.val k.val X)
    (px : M.mem p X) : Near k (digit (ch.2.1 _ _ xr).1 m) 1 := by
  have h := pays _ _ xr _ m.mem _ k.mem _ mark px _ (digit_entry (ch.2.1 _ _ xr).1 m)
  exact ⟨(digit_gap_iff Z hw _ _).mp h.1,(digit_gap_iff Z hw _ _).mp h.2⟩

include hw ord reg onto hb top nt truth ct in
theoremₛ local_continuity : LocalContinuity Z w A E o T D R hw := by
  intro I sub dir x sup inh m p hp
  have hm := m.mem
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gs.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨f,vf⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have ch := read_charge Z ord gs hb top e chk nt vf
  obtain_dep ⟨r,_,xr⟩ := ch.1.choose_spec.2.2.2 _ ((image_member_l e inj all).mpr sup.1)
  have hr := (ch.2.1 _ _ xr).1
  obtain_dep ⟨a,ha,ma⟩ := hr.1.2.2 _ ((image_member_l e inj all).mpr hm)
  obtain_dep ⟨k,hk,rfl⟩ := (all _ _).mp ha
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  obtain_dep ⟨y,hy,s,v,ys,mv,le⟩ := approach_price Z (ezD gs) e inj all nat ch
    (ct Γ gs e chk inj all f vf) sub dir sup inh xr ma
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp ((ch.2.1 _ _ ys).1.1.output_mem_of_pairMember mv)
  obtain_dep ⟨X,xb,mx,_⟩ := truth.1 _ sup.1 _ hm _ hk
  obtain_dep ⟨Y,yb,my,_⟩ := truth.1 _ (sub _ hy) _ hm _ hj
  obtain_dep ⟨i,gi,ix⟩ := (read_true_digit Z ord gs hb top truth e chk inj all vf sup.1 hm hk mx).mp ⟨r,xr,ma⟩
  obtain_dep ⟨l,gl,ly⟩ := (read_true_digit Z ord gs hb top truth e chk inj all vf (sub _ hy) hm hj my).mp ⟨s,ys,mv⟩
  obtain_dep ⟨d,gd,di,dl⟩ := gs.directed i l gi gl
  obtain_dep ⟨q,gq,qp,qd⟩ := gs.directed p d gp gd
  have hq := gs.proper _ gq
  have down {a U} (ga : Γ a) (ub : M.mem U B) (au : M.mem a U) (da : ent d a R) :=
    ((reg.1 _).mp ub).2.1 _ _ (gs.proper _ ga).1 ⟨hq.1,hq.2,
      ord.trans q d a hq.1 (gs.proper _ gd).1 (gs.proper _ ga).1 qd da⟩ au
  refine ⟨y,hy,q,hq.1,qp,?_⟩
  intro c hc cq σ cost pay r₀ s₀ xr₀ ys₀
  have cx := ((reg.1 _).mp xb).2.1 _ _ hq.1 ⟨hc,proper Z hc,cq⟩ (down gi xb ix di)
  have cy := ((reg.1 _).mp yb).2.1 _ _ hq.1 ⟨hc,proper Z hc,cq⟩ (down gl yb ly dl)
  have mid := (digit_gap_iff Z hw ⟨k,hk⟩ ⟨j,hj⟩).mp (fun i hi =>
    (le _ ((image_member_l e inj all).mpr hi)).imp (image_member_l e inj all).mp (fun h => inj h))
  have lhs := (mark_estimate Z hw cost pay xr₀ m ⟨k,hk⟩ mx cx).2
  have rhs := (mark_estimate Z hw cost pay ys₀ m ⟨j,hj⟩ my cy).1
  rw [← add_assoc,← add_assoc]
  exact le_trans lhs (add_le_add_left (le_trans mid (add_le_add_left rhs _)) _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
