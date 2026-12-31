import Formalizations.UniversalNull.StateDigits
import Formalizations.UniversalNull.ForceChargeHit
import Formalizations.UniversalNull.ExhaustiveMarginal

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
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (prof : Profile_d pairs w J h)
    (tab : Table_d M w A B T) (digits : StateDigits Z od b t w A T)
    (col : Column_d pairs w J G T x h)
    (pg' : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j))
variable (nt : NamedCharge_d M w D V b A R o t)

variable (M)
set_predicate DigitTest_d / digitTest_m (v Γ x n k Y) bound in M :=
  ⟪(∃ r, entry_sat_l(x,r,v) ∧ entry_sat_l(n,k,r)) ↔ ∃ p ∈ Γ, p ∈ Y⟫

set_predicate TruthDigits_d / truthDigits_m (w D V b t A B T) in M :=
  ⟪Pricing.table_sat_l(w,A,B,T) ∧ ∃ G, gname_sat_l(D,b,G) ∧
    ∀ x ∈ A, ∀ n ∈ w, ∀ k ∈ w, ∀ Y, Pricing.mark_sat_l(T,x,n,k,Y) →
    ∃ a i j W, check_sat_l(b,x,a) ∧ check_sat_l(b,n,i) ∧ check_sat_l(b,k,j) ∧ check_sat_l(b,Y,W) ∧
      force_all_anchor_sat_l[⟨digitTest_m,digitTest_m_freeClosed⟩] (rowₛ[t,G,a,i,j,W],D,V,D)⟫

variable {M}

include od hb top tab digits nt onto in
theoremₛ force_digits : TruthDigits_d M w D V b t A B T := by
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  refine ⟨tab,G,ng,?_⟩
  intro x hx n hn k hk Y mark
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨i,ci,ni,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l M zf hb k
  obtain_dep ⟨W,cw,nw,_⟩ := zf_check_l M zf hb Y
  refine ⟨a,i,j,W,ca,ci,cj,cw,?_⟩
  let ρ : Env M 6 := ⟨Surface.sp_cons t (Surface.sp_cons G (Surface.sp_cons a (Surface.sp_cons i (Surface.sp_cons j (Surface.sp_cons W (Fin.elim0)))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases nt.1 (Fin.cases ng.1 (Fin.cases na (Fin.cases ni (Fin.cases nj (Fin.cases nw (fun i => i.elim0))))))
  intro p hp nz
  apply forces_countable_l od zf enum onto digitTest_m digitTest_m_freeClosed ρ names hp nz
  intro Ω gs gp η val
  obtain_dep ⟨e,H',K,chk,inj,full,vh,code,read⟩ := digits Ω gs
  have ez := ezD gs
  have trace := gname_value_l zf od gs ng (val 1) e chk
  apply (digitTest_sat_l (atD Ω) ez.1 η).mpr
  change DigitTest_d (atD Ω) (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5)
  have ve : η.bound 0 = H' := qval_unique_l (val 0) vh
  have ex : η.bound 2 = e x := qval_unique_l (val 2) (chk _ _ ca)
  have en : η.bound 3 = e n := qval_unique_l (val 3) (chk _ _ ci)
  have ek : η.bound 4 = e k := qval_unique_l (val 4) (chk _ _ cj)
  have ey : η.bound 5 = e Y := qval_unique_l (val 5) (chk _ _ cw)
  rw [ve,ex,en,ek,ey]
  have ha := (image_member_l e inj full).mpr hx
  have truth := trace_hit e trace inj full Y
  constructor
  · rintro ⟨r,xr,nk⟩
    exact truth.mpr ((read _ hx _ ((code _ ha _).mpr xr) _ hn _ hk _ mark).mpr nk)
  intro hit
  obtain_dep ⟨_,_,ff⟩ := (read_charge Z od gs hb top e chk nt vh).1
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ ha
  exact ⟨r,xr,(read _ hx _ ((code _ ha _).mpr xr) _ hn _ hk _ mark).mp (truth.mp hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
