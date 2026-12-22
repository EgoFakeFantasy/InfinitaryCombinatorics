import Formalizations.UniversalNull.CutMarks
import Formalizations.UniversalNull.CrossPrice
import Formalizations.UniversalNull.TruthRealizations
import Formalizations.UniversalNull.ChangedMasks

/-! Overlapping truth values control all digits in any generic extension. A masked price can be read on either side of its event. -/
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

include Z hx hy ord reg onto hb top nt nc ta tb in
theoremₛ cross_of_marks (ag : MarkAgreement_d M w T x U y) :
    CrossPrice_d M D R b t v x y := by
  apply (cross_price Z ord enum onto hb top nt.1 nc.1).mpr
  intro Γ gs e chk inj all H K vh vk r s xr ys
  have hr := ((read_charge Z ord gs hb top e chk nt vh).2.1 _ _ xr).1
  have hs := ((read_charge Z ord gs hb top e chk nc vk).2.1 _ _ ys).1
  have near n i k (ni : Entry_d (atD Γ) n i r) (nk : Entry_d (atD Γ) n k s) :
      (∀ j, (atD Γ).mem j i → (atD Γ).mem j k ∨ j = k) ∧
      (∀ j, (atD Γ).mem j k → (atD Γ).mem j i ∨ j = i) := by
    obtain_dep ⟨m,hm,rfl⟩ := (all _ _).mp (hr.1.input_mem_of_pairMember ni)
    obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp (hr.1.output_mem_of_pairMember ni)
    obtain_dep ⟨l,hl,rfl⟩ := (all _ _).mp (hs.1.output_mem_of_pairMember nk)
    obtain_dep ⟨X,xb,mx,_⟩ := ta.1 _ hx _ hm _ ha
    obtain_dep ⟨Y,yb,my,_⟩ := tb.1 _ hy _ hm _ hl
    obtain_dep ⟨p,gp,px⟩ := (read_true_digit Z ord gs hb top ta e chk inj all vh hx hm ha mx).mp
      ⟨r,xr,ni⟩
    obtain_dep ⟨q,gq,qy⟩ := (read_true_digit Z ord gs hb top tb e chk inj all vk hy hm hl my).mp
      ⟨s,ys,nk⟩
    obtain_dep ⟨d,gd,dp,dq⟩ := gs.directed _ _ gp gq
    have hd := gs.proper _ gd
    have close := ag _ hm _ ha _ hl _ _ mx my ⟨d,
      ((reg.1 _).mp xb).2.1 _ _ (gs.proper _ gp).1 ⟨hd.1,hd.2,dp⟩ px,
      ((reg.1 _).mp yb).2.1 _ _ (gs.proper _ gq).1 ⟨hd.1,hd.2,dq⟩ qy⟩
    constructor
    · intro j hj
      obtain ⟨u,hu,rfl⟩ := (all _ _).mp hj
      exact (close.1 _ hu).imp (image_member_l e inj all).mpr (congrArg e)
    intro j hj
    obtain ⟨u,hu,rfl⟩ := (all _ _).mp hj
    exact (close.2 _ hu).imp (image_member_l e inj all).mpr (congrArg e)
  exact ⟨fun _ _ _ p q => (near _ _ _ p q).1,fun _ _ _ q p => (near _ _ _ p q).2⟩

variable (M : Structure.{u}) in
set_predicate NameMask_d / nameMask_m (D R b t v W x y) in M :=
  ⟪∃ G i j k, gname_sat_l(D,b,G) ∧ check_sat_l(b,W,i) ∧ check_sat_l(b,x,j) ∧ check_sat_l(b,y,k) ∧
    force_all_anchor_sat_l[⟨crossMaskLaw_m,crossMaskLaw_m_freeClosed⟩] (rowₛ[v,t,G,i,j,k],D,R,D)⟫

include ord hb top in
theoremₛ name_mask_read (mask : NameMask_d M D R b t v W x y)
    {Γ : M.Domain → Prop} (gs : Generic_d M D R D Γ) (e : M.Domain → (atD Γ).Domain)
    (chk : chkD Γ e) (inj : Function.Injective e)
    (all : ∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {H K r s : (atD Γ).Domain} (vh : valD Γ t H) (vk : valD Γ v K)
    (xr : Entry_d (atD Γ) (e x) r H) (ys : Entry_d (atD Γ) (e y) s K) :
    ((∃ p, Γ p ∧ M.mem p W) → ValueEq_d (atD Γ) r s) ∧
    (¬ (∃ p, Γ p ∧ M.mem p W) → ¬ NonzeroValue_d (atD Γ) s) := by
  obtain_dep ⟨G,i,j,k,ng,ci,cj,ck,force⟩ := mask
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨g,vg⟩ := name_value_l (R := R) (z := D) (U := Γ) ng.1
  let ρ : Env M 6 := ⟨Surface.sp_cons v (Surface.sp_cons t (Surface.sp_cons G (Surface.sp_cons i (Surface.sp_cons j (Surface.sp_cons k (Fin.elim0)))))),fun _ => D⟩
  let η : Env (atD Γ) 6 := ⟨Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons g (Surface.sp_cons (e W) (Surface.sp_cons (e x) (Surface.sp_cons (e y) (Fin.elim0)))))),fun _ => H⟩
  have vals : ∀ i, valD Γ (ρ.bound i) (η.bound i) :=
    Fin.cases vk (Fin.cases vh (Fin.cases vg (Fin.cases (chk _ _ ci) (Fin.cases (chk _ _ cj)
      (Fin.cases (chk _ _ ck) (fun i => i.elim0))))))
  have law := (crossMaskLaw_sat_l (atD Γ) (ezD gs).1 η).mp ((forcing_closed_truth_l zf ord gs
    crossMaskLaw_m crossMaskLaw_m_freeClosed ρ η vals).mp ⟨b,gb,force _ hb (gs.proper _ gb).2⟩)
  have hit := trace_hit e (gname_value_l zf ord gs ng vg e chk) inj all W
  exact ⟨fun a => (law r s xr ys).1 (hit.mpr a),fun no => (law r s xr ys).2 (fun a => no (hit.mp a))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
