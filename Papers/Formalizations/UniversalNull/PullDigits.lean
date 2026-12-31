import Formalizations.UniversalNull.TruthDigits
import Formalizations.UniversalNull.PullState
import Formalizations.UniversalNull.CheckedHom
import Formalizations.UniversalNull.MarkAgreement
import Formalizations.UniversalNull.PriceRestriction

/-! Restrict a forced charge along a finite Boolean homomorphism and read the truth value of a single digit. -/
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
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R o) (dst : BooleanZF.Boolean_d pairs K L c)
    (hom : BooleanZF.Bh_d pairs A R o K L c h)
    (nt : NamedCharge_d M w D V b K L c t) (nu : NamedCharge_d M w D V b A R o u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (view : NamedCompositeView Z (D := D) (V := V) b t h u)

include Z od hb top src dst hom nt onto in
theoremₛ named_restriction :
    ∃ u, NamedCharge_d M w D V b A R o u ∧ NamedCompositeView Z (D := D) (V := V) b t h u ∧
      ∀ x y, ent x y h → ∀ p, M.mem p D →
        (ChargeAt_d M D V b u x p ↔ ChargeAt_d M D V b t y p) := by
  apply choose_along Z od hb top enum onto hom.function nt
  intro Ω gs e inj full H ch
  have zz := ezD gs
  exact restrict_charge zz ((boolean_iff zz).mp (checked_boolean Z zz e inj full src))
    ((boolean_iff zz).mp (checked_boolean Z zz e inj full dst)) (check_hom Z zz e inj full hom) ch

include Z od hb top gen in
theoremₛ read_true_digit (tab : TruthDigits_d M w D V b t K B T)
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e) (inj : Function.Injective e)
    (full : ∀ a y, (atD Ω).mem y (e a) ↔ ∃ q, M.mem q a ∧ e q = y)
    {H : (atD Ω).Domain} (vh : valD Ω t H)
    (hx : M.mem x K) (hn : M.mem n w) (hk : M.mem k w) (m : Mark_d M T x n k Y) :
    (∃ r, Entry_d (atD Ω) (e x) r H ∧ Entry_d (atD Ω) (e n) (e k) r) ↔ ∃ p, Ω p ∧ M.mem p Y := by
  obtain_dep ⟨_,G,ng,read⟩ := tab
  obtain_dep ⟨a,i,j,W,ca,ci,cj,cw,force⟩ := read _ hx _ hn _ hk _ m
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons G (Surface.sp_cons a (Surface.sp_cons i (Surface.sp_cons j (Surface.sp_cons W (Fin.elim0)))))),fun _ => D⟩
  let η : Env (atD Ω) 6 := ⟨Surface.sp_cons H (Surface.sp_cons Γ (Surface.sp_cons (e x) (Surface.sp_cons (e n) (Surface.sp_cons (e k) (Surface.sp_cons (e Y) (Fin.elim0)))))),fun _ => Γ⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vh (Fin.cases vg (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ ci) (Fin.cases (chk _ _ cj) (Fin.cases (chk _ _ cw) (fun i => i.elim0))))))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  have hit := (digitTest_sat_l (atD Ω) (ezD gen).1 η).mp ((forcing_closed_truth_l zf od gen
    digitTest_m digitTest_m_freeClosed ρ η vals).mp ⟨b,gb,force _ hb (gen.proper _ gb).2⟩)
  exact hit.trans (trace_hit e (gname_value_l zf od gen ng vg e chk) inj full Y)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
