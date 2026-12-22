import Formalizations.UniversalNull.GenericPoint
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.ForceChargeHit

/-! The maximum principle fixes one name before the generic is chosen. Its positivity test is the original Boolean order. -/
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
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs B S z)
    (pos : PositiveCarrier_d pairs B S z D V b)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

def pointChoice : UnarySchema 5 :=
  {code := closedₛ[pointCharge_m_freeClosed] pointCharge_m}

def PointView (b w B S z t : M.Domain) : Prop :=
  ∀ Ω, ∀ gs : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) →
    ∀ v, valD Ω t v → ∃ Γ, (∀ x, (atD Ω).mem x Γ ↔ ∃ p, Ω p ∧ e p = x) ∧
      PointCharge_d (interp (ezD gs)) v Γ (e w) (e B) (e S) (e z)

include hw od alg pos onto in
theoremₛ point_name :
    ∃ t, NamedCharge_d M w D V b B S z t ∧ PointView Z od b w B S z t := by
  have hb := pos.2.2.1
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨wN,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨BN,cB,nB,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨SN,cS,nS,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨zN,cz,nz,_⟩ := zf_check_l M zf hb z
  let ρ : Env M 5 := ⟨Surface.sp_cons G (Surface.sp_cons wN (Surface.sp_cons BN (Surface.sp_cons SN (Surface.sp_cons zN Fin.elim0)))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases nw (Fin.cases nB (Fin.cases nS (Fin.cases nz (fun i => i.elim0)))))
  obtain_dep ⟨t,nt,pick⟩ := choose_value Z od pointChoice ρ names
  have out : PointView Z od b w B S z t := by
    intro Ω gs e chk inj full v vt
    obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
    have trace := gname_value_l zf od gs ng vg e chk
    refine ⟨Γ,trace,?_⟩
    let η : Env (atD Ω) 5 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e w) (Surface.sp_cons (e B) (Surface.sp_cons (e S) (Surface.sp_cons (e z) Fin.elim0)))),fun _ => Γ⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vg (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cB) (Fin.cases (chk _ _ cS) (Fin.cases (chk _ _ cz) (fun i => i.elim0)))))
    have zz := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) pointChoice.code.erase ↔
        PointCharge_d (interp zz) Y Γ (e w) (e B) (e S) (e z) := by
      have eq : pointChoice.code.erase = pointCharge_m :=
        Definitional.ClosedFormula.erase_of_open pointCharge_m pointCharge_m_freeClosed
      rw [eq]
      exact pointCharge_sat_l (interp zz) zz.1 (η.push Y)
    obtain_dep ⟨u,ok⟩ := generic_point Z hw alg pos gs zz e inj full trace
    exact (law _).mp (pick Ω gs η vals _ vt ⟨u,(law _).mpr ok⟩)
  refine ⟨t,force_charge Z od hb pos.2.2.2 enum onto nt ?_,out⟩
  intro Ω gs e chk inj full v vt
  obtain_dep ⟨_,_,ok⟩ := out _ gs e chk inj full _ vt
  exact ok.1

include Z od alg pos onto in
theoremₛ point_hit (nt : NamedCharge_d M w D V b B S z t)
    (view : PointView Z od b w B S z t) (hx : M.mem x B) (hp : M.mem p D) :
    ChargeAt_d M D V b t x p ↔ ent p x S := by
  have hb := pos.2.2.1
  have top := pos.2.2.2
  rw [must_hit Z od hb top enum onto nt.1 hp]
  constructor
  · intro force
    apply reflect_order Z alg pos.1 enum onto ((pos.1.1 p).mp hp).1 hx
    intro Ω gs gp
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
    obtain_dep ⟨v,vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
    obtain_dep ⟨Γ,trace,ok⟩ := view _ gs e chk inj full _ vt
    have member := (ok.2.1 _ ((full _ _).mpr ⟨x,hx,rfl⟩)).mp (force Ω gs gp e chk inj full v vt)
    obtain_dep ⟨q,gq,eq⟩ := (trace _).mp member
    exact inj eq ▸ gq
  intro px Ω gs gp e chk inj full v vt
  obtain_dep ⟨Γ,trace,ok⟩ := view _ gs e chk inj full _ vt
  exact (ok.2.1 _ ((full _ _).mpr ⟨x,hx,rfl⟩)).mpr
    ((trace _).mpr ⟨x,lift_hit Z alg pos.1 gs gp hx px,rfl⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
