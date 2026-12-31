import Formalizations.UniversalNull.SpanEvent
import Formalizations.UniversalNull.CoreViews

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
open RandomInput
variable (names : FactorNames_d M D V A T t) (pool : Name_pool_d M D A t W)
    (step : Two_step_d M D V D b A T W C S) (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (cl : Clopen_d M w P X)
    (ck : Check_d M b w k) (cu : Check_d M b X u)
variable (xs : KPair_d M x b s) (hx : M.mem x C)
    (sp : Spans Z b w X t s (D := D) (V := V))
    (reg : Regular_d M C S B R z)
variable (book : ClosedBook_d M w P L) (checkL : Check_d M b L l)
    (rand : RandomInput.Full_d pairs w P N O)
    (tab : CoreTable_d pairs w P N I D V b k t l C G)
    (ff : fn h I B)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)

include hw py od oc names step onto cl ck xs hx sp reg book checkL rand tab ff map in
theoremₛ span_core_test (xa : Rpr_d N O N X a) (ay : ent a Y h) (hr : M.mem r C) :
    (M.mem r Y → Cmp_d M C S C r x) ∧
    (ent r x S → ¬ Prefix.AvoidsEvent_d M S Y r) := by
  obtain_dep ⟨p,u,ru,uw,hp,_⟩ := (step.conditions r).mp hr
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp.1 hp.2.1
  have gb := gs.upward _ _ gp step.base hp.2.2
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  have ez := ezD gs
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have ns : Name_d M D s := ⟨W,((two_step_mem_l step xs).mp hx).1,step.closed⟩
  have nu : Name_d M D u := ⟨W,uw,step.closed⟩
  obtain_dep ⟨X',vx⟩ := name_value_l (R := V) (z := D) (U := Ω) ns
  obtain_dep ⟨U',vu⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
  have hX := (two_step_fiber_l od zf gs step gb va X').mpr ⟨x,b,s,hx,gb,xs,vx⟩
  have hU := (two_step_fiber_l od zf gs step gb va U').mpr ⟨r,p,u,hr,gp,ru,vu⟩
  have random := Prefix.read_full_random Z od gs e hw py names inj full step.base gb va vt vp
  have nat := (checked_law Z ez e inj full hw py).1
  have core := closed_expansion
    ((image_member_l e inj full).mpr ((book _).mpr (clopen_closed cl)))
    (sp _ gs e chk inj full _ _ vp vx)
  have view := core_view Z od step oc reg gs va vt gb e inj full chk hw py book vp
    rand ck checkL tab ff map random nat ay (meas_open Z hw py (open_of_clopen cl))
    (random_principal Z hw rand xa) core U'
  constructor
  · intro ry
    have almost := (view.mp ⟨r,p,u,ry,gp,ru,vu⟩).2
    obtain_dep ⟨d,du,dx⟩ := almost_common ez nat random hU hX almost
    obtain_dep ⟨v,_,_,_,_,_,vr,vs⟩ :=
      two_step_common_l od zf gs step oc va vt hr hx ru xs gp gb vu vx du.1 du.2.2 dx
    exact ⟨v,vr,vs.2.2⟩
  intro rx no
  have rel := (rel_force_truth_l od zf gs vu vx vt).mp
    ⟨p,gp,((two_step_le_l step hr hx ru xs).mp rx).2⟩
  have hit := view.mpr ⟨hU,almost_incl ez nat P' ((random.2.1.2.2.2.1 _ hU _ hX).mp rel)⟩
  have oa := random.2.2.1
  exact Prefix.no_fiber_overlap Z od step oc reg gs va vt (ff.output_mem_of_pairMember ay)
    hr ru gp vu no hit ⟨U',below_refl_l oa hU (proper ez hU),oa.refl _ hU⟩

include hw py od oc names step onto cl ck xs hx sp reg book checkL rand tab ff map in
theoremₛ span_core (xa : Rpr_d N O N X a) (ay : ent a Y h) : Rpr_d C S C x Y := by
  have test {r} (hr : M.mem r C) :=
    span_core_test Z hw py od oc names step enum onto cl ck xs hx sp reg book checkL rand tab ff map xa ay hr
  have hy := ff.output_mem_of_pairMember ay
  have op := (reg.1 _).mp hy
  refine ⟨op,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    obtain_dep ⟨r,rx,gap⟩ := Prefix.gap_below Z reg hy hx no
    exact (test rx.1).2 rx.2.2 gap
  intro H oh xh q qy
  have hq := op.1 _ qy
  apply oh.2.2 _ hq.1 hq.2
  intro r rq
  obtain_dep ⟨d,dr,dx⟩ := (test rq.1).1 (op.2.1 _ _ hq.1 rq qy)
  exact ⟨d,dr,oh.2.1 _ _ hx ⟨dr.1,dr.2.1,dx⟩ xh⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
