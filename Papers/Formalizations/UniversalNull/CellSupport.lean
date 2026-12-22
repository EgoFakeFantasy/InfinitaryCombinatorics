import Formalizations.UniversalNull.CarriesAt
import Formalizations.UniversalNull.SampleExtension
import Formalizations.UniversalNull.ValuePositive

/-! For the quotient test only the positive events of a conditional charge matter. Keep every voter inside the cell and send all other voters to one supported ultrafilter there. -/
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

variable (ba : Boolean_d pairs A R z) (ch : Charge_d pairs w A R z f)
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LocalCharge_d / localCharge_m (w A R z f a g) in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,g) ∧ ∀ x ∈ A, ∀ d, BooleanZF.meet_sat_d(A,R,x,a,d) →
    ((∃ r, entry_sat_l(x,r,g) ∧ nonzeroValue_sat_l(r)) ↔
      ∃ r, entry_sat_l(d,r,f) ∧ nonzeroValue_sat_l(r))⟫

include hw ba ch in
theoremₛ local_charge (hit : ChargeHit_d M f a) : ∃ g, LocalCharge_d pairs w A R z f a g := by
  obtain_dep ⟨U,st,au,goodU⟩ := witness_hit Z hw ba ch hit
  have ha := st.1.1 _ au
  obtain_dep ⟨J,I,H,F,tr,pan,good,ultra,agree⟩ := votes_for_charge Z hw ba ch
  obtain_dep ⟨Q,powQ,ff,states⟩ := pan
  obtainₛ G,fg,law := ⟪j ∈ J ↦ Y ∈ Q | ∃ V, entry_sat_l(j,V,F) ∧
    (a ∈ V → Y = V) ∧ (a ∉ V → Y = U)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨V,_,jv⟩ := ff.2.2 _ hj
    by_cases h : M.mem a V
    · exact ⟨V,V,jv,fun _ => rfl,fun n => (n h).elim⟩
    exact ⟨U,V,jv,fun y => (h y).elim,fun _ => rfl⟩
  case unique =>
    rintro j _ Y W ⟨V,jv,y,u⟩ ⟨X,jx,w,t⟩
    obtain rfl := ff.1.2 _ _ _ jv jx
    by_cases h : M.mem a V
    · exact (y h).trans (w h).symm
    exact (u h).trans (t h).symm
  case bound =>
    rintro j Y _ ⟨V,jv,y,u⟩
    by_cases h : M.mem a V
    · exact (y h).symm ▸ ff.output_mem_of_pairMember jv
    exact (u h).symm ▸ (powQ _).mpr st.1.1
  have spec j Y (jy : ent j Y G) : State_d pairs A R z Y ∧ M.mem a Y ∧
      ∀ d, M.mem d Y → ChargeHit_d M f d := by
    obtain_dep ⟨hj,V,jv,yes,no⟩ := (law _ _).mp jy
    by_cases h : M.mem a V
    · rw [yes h]
      exact ⟨states _ _ jv,h,fun d hd => good j hj d ⟨V,jv,hd⟩⟩
    rw [no h]
    exact ⟨st,au,goodU⟩
  have pg : Panel_d pairs A R z J G := ⟨Q,powQ,fg,fun _ _ jy => (spec _ _ jy).1⟩
  obtain_dep ⟨g,cg,lim,_⟩ := panel_charge Z hw ba pg tr ultra
  obtain_dep ⟨_,_,gg⟩ := cg.1
  obtain_dep ⟨s,_,zs⟩ := gg.2.2 _ ba.bot_mem
  obtain_dep ⟨_,h,_,fh,old⟩ := limits_exist Z hw ultra A F
  refine ⟨g,cg,?_⟩
  intro x hx d m
  constructor
  · rintro ⟨r,xr,n,k,nk,i,hi⟩
    by_contra no
    have eq := same_limit Z hw tr ultra (lim _ _ xr) (lim _ _ zs) (by
      intro j _
      constructor
      · rintro ⟨Y,jy,xy⟩
        obtain_dep ⟨sv,ay,yes⟩ := spec _ _ jy
        exact (no (yes _ ((sv.2.2.1 _ hx _ ha _ m).mpr ⟨xy,ay⟩))).elim
      rintro ⟨Y,jy,zy⟩
      exact ((spec _ _ jy).1.1.2.1 zy).elim)
    exact (cg.2.1 _ _ zs).2.1 rfl _ _ (eq ▸ nk) i hi
  rintro ⟨r,dr,nz⟩
  obtain_dep ⟨l,_,dl⟩ := fh.2.2 _ m.1
  obtain_dep ⟨v,_,xv⟩ := gg.2.2 _ hx
  obtain_dep ⟨n,hn,fr⟩ := nonzero_freq Z (old _ _ dl) (le_positive Z hw (ch.2.1 _ _ dr).1
    (real_limit Z hw tr ultra (old _ _ dl)) (agree _ _ _ dr (old _ _ dl)).1 nz)
  refine ⟨v,xv,positive_limit Z hw ultra (fun _ h => h) (lim _ _ xv) hn (frequency_mono Z tr ?_ fr)⟩
  rintro j hj ⟨V,jv,dv⟩
  obtain ⟨xv,av⟩ := ((states _ _ jv).2.2.1 _ hx _ ha _ m).mp dv
  exact ⟨V,(law _ _).mpr ⟨hj,V,jv,fun _ => rfl,fun n => (n av).elim⟩,xv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
