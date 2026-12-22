import Formalizations.UniversalNull.StateDigits
import Formalizations.UniversalNull.OrderPrice

/-! Integrate a name for a weak state over a priced forcing. Precisely the potentially positive values stay positive. -/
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

include hb top reg nt tab onto in
theoremₛ marked_iff (digits : StateDigits Z od b t w A T) (hx : M.mem x A) :
    DigitMarked_d M w T z x ↔ ∃ p, M.mem p D ∧ ChargeAt_d M D V b t x p := by
  constructor
  · rintro ⟨n,hn,k,hk,⟨i,ik⟩,Y,mark,nz⟩
    have point : ∃ p, M.mem p D ∧ M.mem p Y := by
      apply Classical.byContradiction
      intro no
      exact nz (Z.1.eq_of_same_members Y z fun p => ⟨fun h =>
        (no ⟨p,(((reg.1 _).mp (mark_mem tab hx hn hk mark)).1 p h).1,h⟩).elim,fun h => (reg.2.1 p h).elim⟩)
    obtain_dep ⟨p,hp,py⟩ := point
    obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
    obtain_dep ⟨e,H,K,chk,inj,full,vh,code,read⟩ := digits Ω gs
    have hx' := (image_member_l e inj full).mpr hx
    obtain_dep ⟨_,_,ff⟩ := (read_charge Z od gs hb top e chk nt vh).1
    obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ hx'
    have nk := (read x hx r ((code _ hx' _).mpr xr) n hn k hk Y mark).mp ⟨p,gp,py⟩
    obtain_dep ⟨q,gq,pos⟩ := (charge_hit_truth Z od gs hb e chk x vh).mpr
      ⟨r,xr,e n,e k,nk,e i,(image_member_l e inj full).mpr ik⟩
    exact ⟨q,(gs.proper _ gq).1,pos⟩
  rintro ⟨p,hp,pos⟩
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨e,H,K,chk,inj,full,vh,code,read⟩ := digits Ω gs
  obtain_dep ⟨r,xr,m,l,ml,i,il⟩ := (charge_hit_truth Z od gs hb e chk x vh).mp ⟨p,gp,pos⟩
  have pay := (code _ ((image_member_l e inj full).mpr hx) _).mpr xr
  obtain_dep ⟨n,hn,rfl⟩ := (full w m).mp (pay.1.1.input_mem_of_pairMember ml)
  obtain_dep ⟨k,hk,rfl⟩ := (full w l).mp (pay.1.1.output_mem_of_pairMember ml)
  obtain_dep ⟨a,ha,_⟩ := (full k i).mp il
  obtain_dep ⟨Y,_,mark,_⟩ := tab x hx n hn k hk
  obtain_dep ⟨q,_,qy⟩ := (read x hx r pay n hn k hk Y mark).mpr ml
  exact ⟨n,hn,k,hk,⟨a,ha⟩,Y,mark,fun eq => reg.2.1 q (eq ▸ qy)⟩

include hw od hb top nt onto in
theoremₛ average_state (pr : OrderPrice_d pairs w D V) :
    ∃ f, Charge_d pairs w A R o f ∧ ∀ x, M.mem x A →
      (ChargeHit_d M f x ↔ ∃ p, M.mem p D ∧ ChargeAt_d M D V b t x p) := by
  obtain_dep ⟨B,S,z,g,reg,alg,paid⟩ := pr
  obtain_dep ⟨T,tab,digits⟩ := state_digits Z od hb top reg nt
  obtain_dep ⟨f,ch,supp⟩ := table_support Z hw enum onto od reg alg tab
    (state_realizations Z od hb top reg nt digits) paid
  exact ⟨f,ch,fun x hx => (supp _ hx).trans (marked_iff Z od hb top reg nt tab enum onto digits hx)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
