import Formalizations.UniversalNull.HeavySlots
import Formalizations.UniversalNull.DiagonalTruth

/-! Local slalom names. The bound is assumed at t alone. The
generic meeting the finite list of requirements is chosen below q,
and the internal finite comparison is reflected to the ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RowLimit_d / rowLimit_m (s w) bound in M using I₀ :=
  ⟪∀ n ∈ w, ∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,n) ∧
    ∀ i ∈ w, entry_sat_l(n,i,s) → i ∈ X⟫

variable (M : Structure.{u}) in
set_predicate TailHit_d / tailHit_m (s g w k) bound in M :=
  ⟪∀ n ∈ w, n ∉ k → ∀ i ∈ w, entry_sat_l(n,i,g) → entry_sat_l(n,i,s)⟫

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (hw : M.IsOmega w) (ord : Cond_order_d M D V D) (hb : M.mem b D)
  (top : ∀ p, M.mem p D → ent p b V) (ns : Name_d M D s) (cw : Check_d M b w a)

include Z enum onto hw ord hb top ns cw in
theoremₛ forced_limit (ht : M.mem t D)
    (hold : Forces_d M D V D rowLimit_m (((Definable.nilEnv D).push a).push s) t) :
    SlotLimit pairs w D V b s t := by
  intro n hn q hq X xw fx test
  by_cases ne : ∃ i, M.mem i X
  case neg => exact inc Z (fun i hi => (ne ⟨i,hi⟩).elim)
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto hq (Insertion.proper Z hq)
  obtain_dep ⟨i,hi⟩ := ne
  obtain_dep ⟨p,hp,pt,qp,_⟩ := test i hi
  have gp := gen.upward q p gq hp qp
  have gb := gen.upward q b gq hb (top q hq)
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨Y,ys⟩ := name_value_l (R := V) (z := D) (U := Ω) ns
  let N := extension_l M zf D V D Ω
  let ρ := ((Definable.nilEnv D).push a).push s
  let ξ := ((Definable.nilEnv (e D)).push (e w)).push Y
  have val : ∀ i, Qval_d M D V D Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases ys (Fin.cases (chk w a cw) (fun i => i.elim0))
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj all
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have limit : RowLimit_d (pairing ez) Y (e w) :=
    (rowLimit_sat_l (pairing ez) ez.1 ξ).mp
      ((forcing_closed_truth_l zf ord gen rowLimit_m rowLimit_m_freeClosed ρ ξ val).mp
        ⟨t,gen.upward p t gp ht pt,hold⟩)
  obtain_dep ⟨A,le,hit⟩ := limit (e n) (mem.mpr hn)
  apply (RandomCode.finite_le Z ez e inj all hw nat fx).mp
  refine CantorMass.trans ez (inc ez ?_) le
  intro y hy
  obtain_dep ⟨j,hj,rfl⟩ := (all X y).mp hy
  obtain_dep ⟨r,hr,_,qr,x,v,cx,cv,yes⟩ := test j hj
  exact hit (e j) (mem.mpr (xw j hj))
    ((rel_force_truth_l ord zf gen (chk n x cx) (chk j v cv) ys).mp
      ⟨r,gen.upward q r gq hr qr,yes⟩)

include Z enum onto hw ord hb top in
theoremₛ no_tail (pos : Positive_d pairs w D D L F)
    (fg : fn g w w) (skip : ∀ n i, ent n i g → Avoid_d pairs i n s b t D V L F)
    (hp : M.mem p D) (pt : ent p t V) (hk : M.mem k w)
    (capture : ∀ Ω, Generic_d M D V D Ω → Ω p →
      let N := extension_l M zf D V D Ω
      ∀ e : M.Domain → N.Domain,
        (∀ x d, Check_d M b x d → Qval_d M D V D Ω d (e x)) →
        ∀ Y, Qval_d M D V D Ω s Y → TailHit_d N Y (e g) (e w) (e k))
    (ns : Name_d M D s) : False := by
  obtain_dep ⟨m,hm,fr⟩ := pos p hp (Insertion.proper Z hp)
  obtain_dep ⟨n,hn,mn,kn⟩ := join_nat Z hw hm hk
  obtain_dep ⟨i,hi,ni⟩ := fg.2.2 n hn
  obtain_dep ⟨x,cx,nx,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨v,cv,nv,_⟩ := zf_check_l M zf hb i
  refine skip n i ni p hp pt (reduce_rate Z mn fr) ⟨x,v,cx,cv,?_⟩
  apply RandomInput.forced_relation Z enum onto ord hp ns nx nv
  intro Ω gen gp X Y S vx vy vs
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gb
  have ex := qval_unique_l vx (chk n x cx)
  have ey := qval_unique_l vy (chk i v cv)
  subst X
  subst Y
  have nk : ¬ M.mem n k := fun h => KP.mem_irrefl_d kp n (kn n h)
  exact capture Ω gen gp e chk S vs (e n) ((image_member_l e inj all).mpr hn)
    (fun h => nk ((image_member_l e inj all).mp h)) (e i) ((image_member_l e inj all).mpr hi)
    ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 n i g).mp ni)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
