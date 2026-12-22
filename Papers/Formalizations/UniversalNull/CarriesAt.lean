import Formalizations.UniversalNull.WeakLimit
import Formalizations.UniversalNull.DenseTruth
import Formalizations.UniversalNull.ChargeTruth

/-! A hit of a finitely additive charge has a supporting Boolean state. Avoiding the complement below p therefore lets every hit below p be refined inside the event. -/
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

include hw in
theoremₛ witness_hit (ba : Boolean_d pairs A R z) (ch : Charge_d pairs w A R z f)
    (hit : ChargeHit_d M f x) :
    ∃ U, State_d pairs A R z U ∧ M.mem x U ∧ ∀ y, M.mem y U → ChargeHit_d M f y := by
  obtain_dep ⟨J,I,H,F,tr,pan,good,ultra,lim⟩ := votes_for_charge Z hw ba ch
  obtain_dep ⟨r,xr,pos⟩ := hit
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtain_dep ⟨_,g,_,gg,law⟩ := limits_exist Z hw ultra A F
  obtain_dep ⟨s,_,xs⟩ := gg.2.2 _ (ff.input_mem_of_pairMember xr)
  obtain_dep ⟨v,_,zv⟩ := gg.2.2 _ ba.bot_mem
  by_cases yes : ∃ j, M.mem j J ∧ Vote_d M F x j
  · obtain_dep ⟨j,hj,U,ju,xu⟩ := yes
    obtain_dep ⟨_,_,_,states⟩ := pan
    exact ⟨U,states _ _ ju,xu,fun y hy => good j hj y ⟨U,ju,hy⟩⟩
  have eq := same_limit Z hw tr ultra (law _ _ xs) (law _ _ zv) (by
    intro j hj
    refine ⟨fun h => (yes ⟨j,hj,h⟩).elim,?_⟩
    rintro ⟨U,ju,zu⟩
    obtain_dep ⟨_,_,_,states⟩ := pan
    exact ((states _ _ ju).1.2.1 zu).elim)
  subst v
  obtain_dep ⟨n,k,nk,i,hi⟩ := le_positive Z hw (ch.2.1 _ _ xr).1
    (real_limit Z hw tr ultra (law _ _ xs)) (lim _ _ _ xr (law _ _ xs)).1 pos
  exact (null_limit Z tr pan ultra (law _ _ zv) nk i hi).elim

variable (M : Structure.{u}) in
set_predicate CarriesAt_d / carriesAt_m (D V b A R t x p) in M :=
  ⟪∀ r ∈ D, entry_sat_l(r,p,V) → ∀ a ∈ A, chargeAt_sat_l(D,V,b,t,a,r) →
    ∃ d ∈ A, entry_sat_l(d,a,R) ∧ entry_sat_l(d,x,R) ∧ chargeAt_sat_l(D,V,b,t,d,r)⟫

include hw od alg hb top onto nt in
theoremₛ carries_of_neg (hp : M.mem p D) (hx : M.mem x A) (neg : Imp_d pairs A R x z n)
    (avoid : ∀ r, M.mem r D → ent r p V → ¬ ChargeAt_d M D V b t n r) :
    CarriesAt_d M D V b A R t x p := by
  intro r hr rp a ha hit
  obtain_dep ⟨d,m⟩ := alg.meet _ _ ha hx
  obtain ⟨da,dx⟩ := meet_bounds_d pairs alg.order m
  refine ⟨d,m.1,da,dx,(must_hit Z od hb top enum onto nt.1 hr).mpr ?_⟩
  intro Ω gs gr e chk inj full v vt
  have zz := ezD gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have ba := (boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg)
  have ch := read_charge Z od gs hb top e chk nt vt
  obtain_dep ⟨U,st,au,live⟩ := witness_hit zz nat ba ch
    ((charge_hit_truth Z od gs hb e chk a vt).mp ⟨r,gr,hit⟩)
  have x' := (image_member_l e inj full).mpr hx
  apply live
  refine (st.2.2.1 _ ((image_member_l e inj full).mpr ha) _ x' _
    (Birth.checked_meet Z zz e inj full m)).mpr ⟨au,?_⟩
  apply Classical.byContradiction
  intro no
  have nu := (st.2.2.2 _ x' _ (Birth.checked_imp Z zz e inj full alg hx neg)).mpr no
  obtain_dep ⟨q,gq,yes⟩ := (charge_hit_truth Z od gs hb e chk n vt).mpr (live _ nu)
  obtain_dep ⟨s,gs',sr,sq⟩ := gs.directed _ _ gr gq
  have hs := (gs.proper _ gs').1
  exact avoid _ hs (od.trans _ _ _ hs hr hp sr rp)
    (charge_below Z od hb top nt enum onto (gs.proper _ gq).1 hs sq yes)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
