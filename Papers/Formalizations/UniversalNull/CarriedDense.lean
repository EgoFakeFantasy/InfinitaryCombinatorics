import Formalizations.UniversalNull.CarriesAt

/-! Truth on a common quotient is equivalent to the ability to retain any positive reading inside each dense test. Such tests are stable under meets. -/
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
variable (op : Cond_order_d M P W P) (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (fixed : Cba_d pairs B L o) (pp : PositivePart_d M B L o P W)

include od in
theoremₛ carries_below (hp : M.mem p D) (hq : M.mem q D) (qp : ent q p V)
    (sup : CarriesAt_d M D V b A R t x p) : CarriesAt_d M D V b A R t x q :=
  fun _ hr rq => sup _ hr (od.trans _ _ _ hr hq hp rq qp)

include alg in
theoremₛ carries_meet (hx : M.mem x A) (m : Meet_d pairs A R x y d)
    (first : CarriesAt_d M D V b A R t x p) (second : CarriesAt_d M D V b A R t y p) :
    CarriesAt_d M D V b A R t d p := by
  intro r hr rp a ha hit
  obtain_dep ⟨v,hv,va,vx,live⟩ := first _ hr rp _ ha hit
  obtain_dep ⟨s,hs,sv,sy,yes⟩ := second _ hr rp _ hv live
  exact ⟨s,hs,alg.order.trans _ _ _ hs hv ha sv va,
    (m.2 _ hs).mpr ⟨alg.order.trans _ _ _ hs hv hx sv vx,sy⟩,yes⟩

include hw od alg hb top onto nt op part left sec right sct in
theoremₛ truth_carries (truth : TruthOn_d M D V b I K t) (ix : ent i x I) (iy : ent i y K) :
    CarriesAt_d M D V b A R t x y := by
  have hx := ((part.1 _).mp (sec.1.output_mem_of_pairMember ix)).1
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  apply carries_of_neg Z hw od alg hb top enum onto nt (sct.1.output_mem_of_pairMember iy) hx neg
  intro r hr ry hit
  have hn := (part.1 _).mpr ⟨neg.1,hit_nonzero Z od hb top nt enum onto hr hit⟩
  obtain_dep ⟨j,k,nj,rk,kj⟩ := state_upper Z hw od hb top left alg part sec right sct nt
    enum onto op truth n hn r hr hit
  have ki := (sct.2.2 _ _ _ _ rk iy).mp ry
  obtain_dep ⟨d,hd,dn,dk⟩ := left.2.2.2 _ _ nj _ (right.1.output_mem_of_pairMember rk) kj
  have dx := (sec.2.2 _ _ _ _ dk ix).mpr ki
  obtain ⟨ha,ne⟩ := (part.1 _).mp hd
  exact ne (alg.toBoolean_d.disjoint_l pairs hx ha neg ((part.2 _ _).mp dx).2.2
    ((part.2 _ _).mp dn).2.2)

include od hb top onto nt part left sec right sct fixed pp in
theoremₛ carried_dense
    (dense : ∀ a, M.mem a P → ∃ i, M.mem i P ∧ ent i a W ∧
      ∀ x y, ent i x I → ent i y K → CarriesAt_d M D V b A R t x y) :
    TruthOn_d M D V b I K t := by
  apply dense_truth Z od hb top enum onto nt fixed pp left sec right sct
  intro a ha
  obtain_dep ⟨i,hi,ia,holds⟩ := dense a ha
  refine ⟨i,hi,ia,?_⟩
  intro p pi v hv hit x ix
  obtain_dep ⟨y,_,iy⟩ := sct.1.2.2 _ hi
  have hp := right.1.input_mem_of_pairMember pi
  have py := (sct.2.2 _ _ _ _ pi iy).mpr ((pp.2 _ _).mpr
    ⟨hi,hi,fixed.order.refl _ ((pp.1 _).mp hi).1⟩)
  obtain_dep ⟨d,hd,dv,dx,good⟩ := holds _ _ ix iy p hp py _ ((part.1 _).mp hv).1 hit
  have hc := (part.1 _).mpr ⟨hd,hit_nonzero Z od hb top nt enum onto hp good⟩
  exact ⟨d,⟨hc,proper Z hc,(part.2 _ _).mpr ⟨hc,hv,dv⟩⟩,
    (part.2 _ _).mpr ⟨hc,sec.1.output_mem_of_pairMember ix,dx⟩⟩


include od alg hb top onto nt in
theoremₛ carries_neg (carry : CarriesAt_d M D V b A R t x p) (hx : M.mem x A)
    (neg : Imp_d pairs A R x z n) (hr : M.mem r D) (rp : ent r p V) :
    ¬ ChargeAt_d M D V b t n r := by
  intro yes
  obtain_dep ⟨d,hd,dn,dx,live⟩ := carry r hr rp n neg.1 yes
  exact hit_nonzero Z od hb top nt enum onto hr live
    (alg.toBoolean_d.disjoint_l pairs hx hd neg dx dn)

include hw od alg hb top onto nt in
theoremₛ carries_positive (carry : CarriesAt_d M D V b A R t x p)
    (hp : M.mem p D) (hx : M.mem x A) : ChargeAt_d M D V b t x p := by
  obtain_dep ⟨d,greatest⟩ := alg.imp z z alg.bot_mem alg.bot_mem
  have yes : ChargeAt_d M D V b t d p := by
    apply (must_hit Z od hb top enum onto nt.1 hp).mpr
    intro Ω gs _ e chk inj full v vt
    have ch := read_charge Z od gs hb top e chk nt vt
    have zz := ezD gs
    have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
    obtain_dep ⟨_,_,ff⟩ := ch.1
    obtain_dep ⟨s,_,ds⟩ := ff.2.2 _ ((image_member_l e inj full).mpr greatest.1)
    obtain_dep ⟨a,_,ha⟩ := nat.1.1
    obtain_dep ⟨n,sn,hn⟩ := nat.1.2 _ ha
    obtain_dep ⟨k,_,nk⟩ := (ch.2.1 _ _ ds).1.1.2.2 _ hn
    have eq := (ch.2.1 _ _ ds).2.2 (by
      intro q hq
      obtain_dep ⟨u,hu,rfl⟩ := (full _ _).mp hq
      exact (image_entry_iff_l e inj full (KP.exists_pair kp) zz.1 _ _ _).mp
        ((greatest.2 u hu).mpr (fun _ m => (meet_bounds_d pairs alg.order m).2))) n k nk
    subst k
    exact ⟨s,ds,n,n,nk,a,(sn _).mpr (.inr fun _ => Iff.rfl)⟩
  obtain_dep ⟨a,_,_,ax,live⟩ := carry p hp (od.refl _ hp) d greatest.1 yes
  exact charge_at_mono Z hw od hb top alg nt enum onto hp hx ax live

include hw od alg hb top onto nt op part left sec right sct in
theoremₛ truth_exact (truth : TruthOn_d M D V b I K t) (ix : ent i x I) (iy : ent i y K)
    (hp : M.mem p D) : ChargeAt_d M D V b t x p ↔ ent p y V := by
  refine ⟨truth _ _ _ ix iy _ hp,fun py => ?_⟩
  have carry := truth_carries Z hw od alg hb top enum onto nt op part left sec right sct truth ix iy
  exact carries_positive Z hw od alg hb top enum onto nt
    (carries_below od (sct.1.output_mem_of_pairMember iy) hp py carry) hp
      ((part.1 _).mp (sec.1.output_mem_of_pairMember ix)).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
