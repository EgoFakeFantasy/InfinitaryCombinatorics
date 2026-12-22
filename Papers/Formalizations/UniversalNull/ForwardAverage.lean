import Formalizations.UniversalNull.CheckedFloor
import Formalizations.UniversalNull.ForceSectionState
import Formalizations.UniversalNull.ChangedInput
import Formalizations.UniversalNull.ForceChargeHit
import Formalizations.UniversalNull.RateAgreement

/-! Integrate the random sections once in the extension carrying the table state. Support on every positive old digit bound passes to this single integral. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs A R z)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Average
variable (nt : NamedCharge_d M w D V b A R z t)
open YesMetaZFC.SetTheory.InnerModel

include Z od hb top in
theoremₛ named_section_view (code : NamedSection_d M w A R z B S o X D V b t u) :
    SectionView Z od w b A R z X t u := by
  obtain_dep ⟨k,a,d,l,q,j,p,x,ck,ca,cd,cl,cq,cj,cp,cx,law⟩ := code
  intro Ω gs e chk _ _ H K th uk
  obtain_dep ⟨v,gv⟩ := gs.inhabited
  have gb := gs.upward _ _ gv hb (top _ (gs.proper _ gv).1)
  let ρ : Env M 10 := ⟨Surface.sp_cons u (Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons d (Surface.sp_cons l (Surface.sp_cons q (Surface.sp_cons j (Surface.sp_cons p (Surface.sp_cons x (Fin.elim0)))))))))),fun _ => D⟩
  let η : Env (atD Ω) 10 := ⟨Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e z) (Surface.sp_cons (e B) (Surface.sp_cons (e S) (Surface.sp_cons (e o) (Surface.sp_cons (e X) (Fin.elim0)))))))))),fun _ => H⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases uk (Fin.cases th (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ca)
      (Fin.cases (chk _ _ cd) (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cq)
      (Fin.cases (chk _ _ cj) (Fin.cases (chk _ _ cp) (Fin.cases (chk _ _ cx) (fun i => i.elim0))))))))))
  exact ((sectionStep_sat_l (interp (ezD gs)) (ezD gs).1 η).mp
    ((forcing_closed_truth_l zf od gs sectionStep_m sectionStep_m_freeClosed ρ η vals).mp
      ⟨b,gb,law _ hb (gs.proper _ gb).2⟩)).2

variable (M : Structure.{u}) in
set_predicate ForwardAverage_d / forwardAverage_m (w D V b Y L c A R z B S o δ X σ u) in M :=
  ⟪namedCharge_sat_l(w,D,V,b,B,S,o,u) ∧ ∃ t, namedCharge_sat_l(w,D,V,b,A,R,z,t) ∧
    namedAgreement_sat_l(D,V,b,t,δ,σ) ∧ namedSection_sat_l(w,A,R,z,B,S,o,X,D,V,b,t,u)⟫

variable (ns : NamedCharge_d M w D V b Y L c σ)
    (base : Cba_d pairs Y L c) (hom : Bh_d pairs A R z Y L c δ)

include od hb top onto alg ns base hom in
theoremₛ average_with_pull (ready : SectionAvailable_d M w A R z B S o X D V b) :
    ∃ u, ForwardAverage_d M w D V b Y L c A R z B S o δ X σ u ∧
      ∃ t, NamedCharge_d M w D V b A R z t ∧ NamedCompositeView Z (D := D) (V := V) b σ δ t ∧
        SectionView Z od w b A R z X t u := by
  obtain_dep ⟨t,nt,cmp,_⟩ := named_restriction Z od hb top alg.toBoolean_d base.toBoolean_d hom ns enum onto
  obtain_dep ⟨u,nu,view⟩ := choose_section Z od enum onto hb top nt ready
  refine ⟨u,⟨nu,t,nt,force_agreement Z od hb top enum onto nt.1 ns.1 ?_,
    named_section Z od enum onto hb top nt nu view⟩,t,nt,cmp,view⟩
  intro Ω gs e chk inj full H K th sk x y r xy xr
  obtain_dep ⟨y',xy',yr⟩ := (cmp Ω gs e chk inj full K H sk th x r).mp xr
  have ff : (atD Ω).IsSetFunctionFromTo (interp (ezD gs)) (e δ) (e A) (e Y) :=
    image_function_l e inj full hom.function
  have eq := ff.1.2 _ _ _ xy' xy
  subst y'
  exact ⟨r,yr,same_digit_value (ezD gs) ((read_charge Z od gs hb top e chk ns sk).2.1 _ _ yr).1⟩

include od hb top onto alg ns base hom in
theoremₛ forward_average (ready : SectionAvailable_d M w A R z B S o X D V b) :
    ∃ u, ForwardAverage_d M w D V b Y L c A R z B S o δ X σ u := by
  obtain_dep ⟨u,avg,_⟩ := average_with_pull Z od alg hb top enum onto ns base hom ready
  exact ⟨u,avg⟩

include Z hw od hb top onto in
theoremₛ average_floor (reg : Regular_d M E J A R z)
    (avg : ForwardAverage_d M w D V b Y L c A R z B S z δ X σ u)
    (hx : M.mem x B) (vm : M.mem v A) (vy : ent v y δ) (low : MarkFloor_d M w X x v)
    (hp : M.mem p D) (hit : ChargeAt_d M D V b σ y p)
    (ns : NamedCharge_d M w D V b Y L c σ) : ChargeAt_d M D V b u x p := by
  obtain_dep ⟨nu,t,nt,agree,code⟩ := avg
  apply (must_hit Z od hb top enum onto nu.1 hp).mpr
  intro Ω gs gp e chk inj full F uf
  obtain_dep ⟨h,th⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨g,sg⟩ := name_value_l (R := V) (z := D) (U := Ω) ns.1
  have zz := ezD gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have old := read_charge Z od gs hb top e chk nt th
  have given := read_charge Z od gs hb top e chk ns sg
  have view := named_section_view Z od hb top code Ω gs e chk inj full _ _ th uf
  apply checked_floor_price Z zz e inj full nat reg old (read_charge Z od gs hb top e chk nu uf) view low hx
  obtain_dep ⟨r,yr,pos⟩ := (charge_hit_truth Z od gs hb e chk y sg).mp ⟨p,gp,hit⟩
  obtain_dep ⟨s,_,vs⟩ := old.1.choose_spec.2.2.2 _ ((image_member_l e inj full).mpr vm)
  obtain_dep ⟨r',yr',eq⟩ := read_agreement Z od hb top agree _ gs e chk inj full _ _ th sg _ _ _
    ((image_entry_iff_l e inj full (KP.exists_pair kp) zz.1 _ _ _).mp vy) vs
  obtain rfl := given.1.choose_spec.2.1.2 _ _ _ yr yr'
  exact ⟨s,vs,le_positive zz nat (given.2.1 _ _ yr).1 (old.2.1 _ _ vs).1 eq.2 pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
