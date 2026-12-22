import Formalizations.UniversalNull.ForestCompletion
import Formalizations.UniversalNull.Preservation
import YesMetaZFC.Model.Forcing.Boolean.RegularValues

/-! An exact projection of condition orders induces an actual complete
Boolean embedding in the opposite direction. Its image consists exactly
of regular open sets constant on the fibres. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {C H J Q K S A B L E F U Y W z : M.Domain}

variable (M : Structure.{u}) in
set_predicate Saturated_d / saturated_m (f U) in M :=
  ⟪∀ c d p, entry_sat_l(c,p,f) → entry_sat_l(d,p,f) → c ∈ U → d ∈ U⟫

include Z in
theoremₛ proper {x A : M.Domain} (hx : M.mem x A) : x ≠ A :=
  fun e => KP.mem_irrefl_d kp A (e ▸ hx)

variable (pr : Projection_d pairs C H D V f)
include pr

theoremₛ read_pull (pull : Rpull_d C C f U W) (cp : ent c p f) :
    M.mem c W ↔ M.mem p U := by
  have hc := pr.1.input_mem_of_pairMember cp
  refine (pull c).trans ⟨?_,fun h => ⟨hc,proper Z hc,p,cp,h⟩⟩
  rintro ⟨_,_,q,cq,h⟩
  exact (pr.1.1.2 c q p cq cp) ▸ h

theoremₛ lift_below (cp : ent c p f) (below : Below_d M D V D q p) :
    ∃ d, Below_d M C H C d c ∧ ent d q f := by
  obtain_dep ⟨d,hd,dc,dq⟩ := pr.2.2.2 c p cp q below.1 below.2.2
  exact ⟨d,⟨hd,proper Z hd,dc⟩,dq⟩

theoremₛ lower_below (cp : ent c p f) (below : Below_d M C H C d c) :
    ∃ q, Below_d M D V D q p ∧ ent d q f := by
  obtain_dep ⟨q,hq,dq⟩ := pr.1.2.2 d below.1
  exact ⟨q,⟨hq,proper Z hq,pr.2.2.1 d c q p dq cp below.2.2⟩,dq⟩

theoremₛ pull_regular (pull : Rpull_d C C f U W) (openU : Ropen_d D V D U) :
    Ropen_d C H C W := by
  have read c (hc : M.mem c W) : ∃ p, ent c p f ∧ M.mem p U := ((pull c).mp hc).2.2
  refine ⟨fun c hc => ⟨((pull c).mp hc).1,((pull c).mp hc).2.1⟩,?_,?_⟩
  · intro c d _ dc cw
    obtain_dep ⟨p,cp,pu⟩ := read c cw
    obtain_dep ⟨q,qp,dq⟩ := lower_below Z pr cp dc
    exact (read_pull Z pr pull dq).mpr (openU.2.1 p q (openU.1 p pu).1 qp pu)
  intro c hc _ dense
  obtain_dep ⟨p,hp,cp⟩ := pr.1.2.2 c hc
  apply (read_pull Z pr pull cp).mpr
  apply openU.2.2 p hp (proper Z hp)
  intro q qp
  obtain_dep ⟨d,dc,dq⟩ := lift_below Z pr cp qp
  obtain_dep ⟨a,ad,aw⟩ := dense d dc
  obtain_dep ⟨r,rq,ar⟩ := lower_below Z pr dq ad
  exact ⟨r,rq,(read_pull Z pr pull ar).mp aw⟩

theoremₛ descend_regular (openW : Ropen_d C H C W) (sat : Saturated_d M f W) :
    ∃ U, Ropen_d D V D U ∧ Rpull_d C C f U W := by
  obtainₛ U,cut := ⟪p ∈ D | ∃ c ∈ W, entry_sat_l(c,p,f)⟫
  have read c p (cp : ent c p f) : M.mem c W ↔ M.mem p U := by
    refine ⟨fun cw => (cut p).mpr ⟨pr.1.output_mem_of_pairMember cp,c,cw,cp⟩,?_⟩
    intro pu
    obtain_dep ⟨_,d,dw,dp⟩ := (cut p).mp pu
    exact sat d c p dp cp dw
  refine ⟨U,⟨fun p pu => ⟨((cut p).mp pu).1,proper Z ((cut p).mp pu).1⟩,?_,?_⟩,?_⟩
  · intro p q _ qp pu
    obtain_dep ⟨_,c,cw,cp⟩ := (cut p).mp pu
    obtain_dep ⟨d,dc,dq⟩ := lift_below Z pr cp qp
    exact (read d q dq).mp (openW.2.1 c d (openW.1 c cw).1 dc cw)
  · intro p hp _ dense
    obtain_dep ⟨c,hc,cp⟩ := pr.2.1 p hp
    apply (read c p cp).mp
    apply openW.2.2 c hc (proper Z hc)
    intro d dc
    obtain_dep ⟨q,qp,dq⟩ := lower_below Z pr cp dc
    obtain_dep ⟨r,rq,ru⟩ := dense q qp
    obtain_dep ⟨a,ad,ar⟩ := lift_below Z pr dq rq
    exact ⟨a,ad,(read a r ar).mpr ru⟩
  intro c
  constructor
  · intro cw
    obtain ⟨hc,ne⟩ := openW.1 c cw
    obtain_dep ⟨p,_,cp⟩ := pr.1.2.2 c hc
    exact ⟨hc,ne,p,cp,(read c p cp).mp cw⟩
  rintro ⟨_,_,p,cp,pu⟩
  exact (read c p cp).mpr pu

variable (O : Cond_order_d M C H C) (L₀ : Cond_order_d M D V D)
    (small : Regular_d M D V K S z) (big : Regular_d M C H A R z)
    (src : BooleanZF.Cba_d pairs K S z) (tgt : BooleanZF.Cba_d pairs A R z)

include small big src tgt O L₀ in
theoremₛ complete_pull :
    ∃ F, BooleanZF.Cbh_d pairs K S z A R z F ∧
      (∀ U W, ent U W F ↔ M.mem U K ∧ Rpull_d C C f U W) ∧
      ∀ U Y W, ent U W F → ent Y W F → U = Y := by
  obtainₛ F,fn,graph := ⟪U ∈ K ↦ W ∈ A | rpull_sat_l(C,C,f,U,W)⟫ using pairs
  case total => exact fun U _ => rpull_exists_l zf C C f U
  case unique => exact fun _ _ x y a b => Z.1.eq_of_same_members x y fun c => (a c).trans (b c).symm
  case bound => exact fun U W hu h => (big.1 W).mpr (pull_regular Z pr h ((small.1 U).mp hu))
  have read U W (uw : ent U W F) c p (cp : ent c p f) :=
    read_pull Z pr ((graph U W).mp uw).2 cp
  have inp := fun {x y} (h : ent x y F) => fn.input_mem_of_pairMember h
  have out := fun {x y} (h : ent x y F) => fn.output_mem_of_pairMember h
  have origin {x p} (hx : M.mem x K) (px : M.mem p x) := (((small.1 x).mp hx).1 p px).1
  have target {x c} (hx : M.mem x A) (cx : M.mem c x) := (((big.1 x).mp hx).1 c cx).1
  have localEq x y (hx : M.mem x A) (hy : M.mem y A)
      (test : ∀ c p, ent c p f → (M.mem c x ↔ M.mem c y)) : x = y := by
    apply Z.1.eq_of_same_members x y
    intro c
    constructor
    · intro cx
      obtain_dep ⟨p,_,cp⟩ := pr.1.2.2 c (target hx cx)
      exact (test c p cp).mp cx
    intro cy
    obtain_dep ⟨p,_,cp⟩ := pr.1.2.2 c (target hy cy)
    exact (test c p cp).mpr cy
  refine ⟨F,⟨⟨fn,?_,?_,?_⟩,?_⟩,graph,?_⟩
  · refine (graph z z).mpr ⟨src.bot_mem,fun c => ⟨fun h => (big.2.1 c h).elim,?_⟩⟩
    rintro ⟨_,_,p,_,h⟩
    exact (small.2.1 p h).elim
  · intro a b m x y t ax by' mt meet
    obtain_dep ⟨d,cut⟩ := tgt.meet x y (out ax) (out by')
    have eq : d = t := by
      apply localEq d t cut.1 (out mt)
      intro c p cp
      exact (ropen_meet_values_l zf big.1 big.2.2 tgt.toBoolean_d (out ax) (out by') cut c).trans
        ((and_congr (read a x ax c p cp) (read b y by' c p cp)).trans
          ((ropen_meet_values_l zf small.1 small.2.2 src.toBoolean_d (inp ax) (inp by') meet p).symm.trans
            (read m t mt c p cp).symm))
    exact eq ▸ cut
  · intro a n x y ax ny neg
    obtain_dep ⟨d,comp⟩ := tgt.imp x z (out ax) tgt.bot_mem
    have eq : d = y := by
      apply localEq d y comp.1 (out ny)
      intro c p cp
      have hc := pr.1.input_mem_of_pairMember cp
      have hp := pr.1.output_mem_of_pairMember cp
      refine (ropen_neg_values_l zf O big.1 big.2.2 tgt.toBoolean_d big.2.1 (out ax) comp c).trans
        (Iff.trans ?_ (read n y ny c p cp).symm)
      rw [ropen_neg_values_l zf L₀ small.1 small.2.2 src.toBoolean_d small.2.1 (inp ax) neg p]
      constructor
      · rintro ⟨_,_,h⟩
        refine ⟨hp,proper Z hp,?_⟩
        intro q qp qa
        obtain_dep ⟨v,vc,vq⟩ := lift_below Z pr cp qp
        exact h v vc ((read a x ax v q vq).mpr qa)
      rintro ⟨_,_,h⟩
      refine ⟨hc,proper Z hc,?_⟩
      intro v vc vx
      obtain_dep ⟨q,qp,vq⟩ := lower_below Z pr cp vc
      exact h q qp ((read a x ax v q vq).mp vx)
    exact eq ▸ comp
  · intro E a x sub sup ax
    refine ⟨?_,?_⟩
    · intro b y hb by'
      refine (big.2.2 y x).mpr ⟨out by',out ax,?_⟩
      intro c cy
      obtain_dep ⟨p,_,cp⟩ := pr.1.2.2 c (target (out by') cy)
      exact (read a x ax c p cp).mpr
        (((small.2.2 b a).mp (sup.2.1 b hb)).2.2 p ((read b y by' c p cp).mp cy))
    intro d hd upper
    obtain_dep ⟨W,union,values⟩ := ropen_sup_values_l zf L₀ small.1 small.2.2 src.order sub sup
    refine (big.2.2 x d).mpr ⟨out ax,hd,?_⟩
    intro c cx
    have hc := target (out ax) cx
    obtain_dep ⟨p,_,cp⟩ := pr.1.2.2 c hc
    have dense := ((values p).mp ((read a x ax c p cp).mp cx)).2.2
    apply ((big.1 d).mp hd).2.2 c hc (proper Z hc)
    intro v vc
    obtain_dep ⟨q,qp,vq⟩ := lower_below Z pr cp vc
    obtain_dep ⟨r,rq,rw⟩ := dense q qp
    obtain_dep ⟨b,hb,rb⟩ := (union r).mp rw
    obtain_dep ⟨y,_,by'⟩ := fn.2.2 b (sub b hb)
    obtain_dep ⟨t,tv,tr⟩ := lift_below Z pr vq rq
    exact ⟨t,tv,((big.2.2 y d).mp (upper b y hb by')).2.2 t ((read b y by' t r tr).mpr rb)⟩
  intro U Y W uw yw
  apply Z.1.eq_of_same_members U Y
  intro p
  constructor
  · intro pu
    obtain_dep ⟨c,_,cp⟩ := pr.2.1 p (origin (inp uw) pu)
    exact (read Y W yw c p cp).mp ((read U W uw c p cp).mpr pu)
  intro py
  obtain_dep ⟨c,_,cp⟩ := pr.2.1 p (origin (inp yw) py)
  exact (read U W uw c p cp).mp ((read Y W yw c p cp).mpr py)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
