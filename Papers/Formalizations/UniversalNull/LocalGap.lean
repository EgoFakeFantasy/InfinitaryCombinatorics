import Formalizations.UniversalNull.LocalGenerators
import Formalizations.UniversalNull.CutSeparation
import Formalizations.UniversalNull.LocalContinuity

/-! A positive event admits arbitrarily large digits after strengthening. On such a decision the local probes preclude a fixed gap. -/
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

def ProbesBound (w A E o T Q D x : M.Domain) (nat : M.IsOmega w) (c : Mesh Z nat) : Prop :=
  ∀ a, M.mem a D → ∃ σ f g, ∃ test : ProbePair_d pairs w A E o T Q a σ f g,
    ∀ m : Mesh Z nat, ∀ r s, ent x r f → ent x s g → CloseAt_d M m.val r s →
    ∀ u, ∀ xu : ent x u σ, digit (test.1.2.1 _ _ xu).1 m ≤ c

include hw hx ord reg onto hb top nt truth in
theoremₛ no_local_gap (eq : LocalEquality_d pairs w A E o T Q D R x) (c : Mesh Z hw)
    (gap : ProbesBound Z w A E o T Q D x hw c)
    (hp : M.mem p D) (hit : ChargeAt_d M D R b t x p) : False := by
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  have gb := gs.upward _ _ gp hb (top _ hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨f,vf⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have ch := read_charge Z ord gs hb top e chk nt vf
  obtain_dep ⟨r,xr,n,k,nk,i,ik⟩ := (charge_hit_truth Z ord gs hb e chk x vf).mp ⟨p,gp,hit⟩
  have hr := (ch.2.1 _ _ xr).1
  obtain_dep ⟨m,hm,rfl⟩ := (all _ _).mp (hr.1.input_mem_of_pairMember nk)
  obtain_dep ⟨l,hl,rfl⟩ := (all _ _).mp (hr.1.output_mem_of_pairMember nk)
  obtain_dep ⟨j,hj,_⟩ := (all _ _).mp ik
  let u : Mesh Z hw := ⟨m,hm⟩
  let v : Mesh Z hw := ⟨l,hl⟩
  have pos : 0 < v := (pos_iff v).mpr ⟨j,hj⟩
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  apply pos.not_ge
  apply remove_error ((c+1+1)*u)
  intro d
  rw [zero_mul,zero_add]
  obtain_dep ⟨k',hk',dk⟩ := hr.1.2.2 _ ((image_member_l e inj all).mpr d.mem)
  obtain_dep ⟨j',hj',rfl⟩ := (all _ _).mp hk'
  let h : Mesh Z hw := ⟨j',hj'⟩
  have bound := reflect_cross Z (ezD gs) e inj all hw nat u v d h hr nk dk
  obtain_dep ⟨Y,yb,my,_⟩ := truth.1 _ hx _ d.mem _ hj'
  obtain_dep ⟨a,ga,ay⟩ := (read_true_digit Z ord gs hb top truth e chk inj all vf hx d.mem hj' my).mp
    ⟨r,xr,dk⟩
  have ha := (gs.proper _ ga).1
  obtain_dep ⟨q,hq,qa,close⟩ := eq _ d.mem _ ha
  have qy := ((reg.1 _).mp yb).2.1 _ _ ha ⟨hq,proper Z hq,qa⟩ ay
  obtain_dep ⟨σ,f₀,g₀,test,absent⟩ := gap _ hq
  obtain_dep ⟨a₀,xa⟩ := test.2.2.1.1 _ hx
  obtain_dep ⟨b₀,xb⟩ := test.2.2.2.1.1 _ hx
  obtain_dep ⟨s,_,xs⟩ := test.1.1.choose_spec.2.2.2 _ hx
  have small := absent d _ _ xa xb (close q hq (ord.refl _ hq) _ _ _ test _ _ xa xb) _ xs
  have hd := (mark_estimate Z hw test.1 test.2.1 xs d h my qy).1
  exact le_trans bound (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_trans hd (add_le_add_left small _)) _) u.nonneg)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
