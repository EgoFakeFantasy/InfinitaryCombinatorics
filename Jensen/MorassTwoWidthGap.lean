import MorassTwoReflection
import MorassTwoSeed

/-! # Strict separation on a club below κ

A lower diagram with a full upper table cannot share its proper
widths on a stationary set with a gap-one morass of height κ.
The comparison takes place in the model, at the actual row κ of
the lower diagram. No hypothesis on the splitting schedule is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate WidthGap_d / morassTwoWidthGap_m (κ D V) in M :=
  ⟪∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ C, i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
    ∀ u A v B, Cell_d(D,i,u,A) → Cell_d(V,i,v,B) → u ∈ v⟫

namespace TraceComparison
variable (ctx : TraceComparison Z ω κ θ α D U V h H N)
include ctx

theoremₛ compare (closed : TraceClosed_d D U V κ α i)
    (di : Cell_d D i u A) (vi : Cell_d V i v B) : M.mem u v := by
  obtain ⟨ik,lim,levels,points⟩ := closed
  obtain ⟨t,ti⟩ := lim.2.1
  obtain ⟨a,E,f,ci,fi,⟨x,xa,xk⟩,_⟩ := levels _ ti
  have ih := ctx.top.ord.transitive _ ctx.top.mem _ ik
  have oa := ctx.top.stages.ord ih ci
  have m := (ctx.top.stages.row ctx.top.mem ctx.top.cell).map ci fi
  have ix := m.level_rank Z lim.1 oa xa fun l li =>
    ctx.top.pair_below ci fi xa xk (ctx.base.ord.transitive _ ik _ li) (levels _ li)
  have xh := ctx.lower.down ctx.lowerMem
    (ctx.base.ord.transitive _ (ctx.upperLow _ ik _ _ ci) _ xa)
  obtain ⟨w,F,dx⟩ := ctx.lower.cell xh
  have uw := lower_width_le ctx.lower xh di dx ix
  obtain ⟨s,g,gi,sa⟩ := ctx.other.reaches ctx.top.mem i ik α ctx.mark
  have sv := ctx.other.point ih vi (ctx.other.bounds ctx.top.mem gi sa).1
  have ws : Le_d w s := by
    refine m.point_rank xa dx (ctx.lower.row xh dx).1 ctx.other ctx.top.mem gi sa ?_
    intro r rw
    have lr : Label_d D x r := ⟨w,F,dx,rw⟩
    obtain ⟨y,ly,ry,_⟩ := m.fn.point (.inr xa) xk lr
    have seen := points y ⟨a,E,f,x,r,ci,fi,xa,xk,lr,ry⟩
    obtain ⟨b,bs,by'⟩ := seen.read ctx.other ctx.top.mem (ctx.label ly) gi sa
    exact ⟨b,bs,y,ry,by'⟩
  have ov := (ctx.other.row ih vi).1
  rcases uw.trans ws (ov.mem sv) with rfl|us
  · exact sv
  exact ov.transitive _ sv _ us

theoremₛ width_gap : WidthGap_d κ D V := by
  obtain ⟨C,club,pts⟩ := ctx.club
  refine ⟨C,club,?_⟩
  intro i ic
  have p := pts i ic
  exact ⟨p.1,p.2.1,fun _ _ _ _ => ctx.compare p⟩

end TraceComparison

theoremₛ System_d.width_gap (sys : System_d (pairs Z) κ θ μ D U)
    (base : Base Z ω κ) (kt : M.mem κ θ) (ot : M.IsOrdinal θ)
    (v : Simplified_d (pairs Z) κ θ V) : WidthGap_d κ D V := by
  obtain ⟨⟨⟨h,hs,d⟩,narrow,_⟩,low,⟨H,Hs,s⟩,up,_,N,c⟩ := sys
  obtain ⟨⟨H',p,e⟩,_,F,vc⟩ := v
  obtain rfl := same_successor Z p Hs
  have oh := KP.successor_isOrdinal (ZF.modelsKP Z) ot hs
  have oH := KP.successor_isOrdinal (ZF.modelsKP Z) base.ord Hs
  have kh := oh.transitive _ hs.predecessor_mem _ kt
  obtain ⟨α,A,w⟩ := d.1.cell kh
  have cmp : TraceComparison Z ω κ θ α D U V h H' N :=
    ⟨base,⟨s,oH,Hs.predecessor_mem,base.lim,c⟩,kt,up,⟨oh,d⟩,kh,low,⟨A,w⟩,
      ⟨oH,e⟩,θ,F,vc,(narrow κ kt α A w).1⟩
  exact cmp.width_gap

theoremₛ WidthGap_d.no_copies (gap : WidthGap_d κ D V)
    (base : Base Z ω κ) (v : Simplified_d (pairs Z) κ θ V) :
    ¬ Copies_d κ V D := by
  intro copy
  obtain ⟨C,hc,pts⟩ := gap
  obtain ⟨i,ic,_⟩ := hc.2 _ base.wk
  obtain ⟨ik,_,strict⟩ := pts i ic
  obtain ⟨⟨h,s,e⟩,_⟩ := v
  have ih := (KP.successor_isOrdinal (ZF.modelsKP Z) base.ord s).transitive _ s.predecessor_mem _ ik
  obtain ⟨w,A,c⟩ := e.1.cell ih
  exact KP.mem_irrefl_d (ZF.modelsKP Z) w (strict _ _ _ _ ((copy i ik _ _).mpr c) c)

theoremₛ System_d.no_copies (sys : System_d (pairs Z) κ θ μ D U)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (v : Simplified_d (pairs Z) κ θ V) : ¬ Copies_d κ V D :=
  (sys.width_gap base (base.next ht).1 ht.1 v).no_copies base v

variable (I : kpair_convention_l.Interpretation M) in
set_predicate WidthSeparation_d / morassTwoWidthSeparation_m () in M using I :=
  ⟪∀ ω κ θ μ D U V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → κ ∈ θ →
    Formula.satisfies_isOrdinal_iff(θ) → System_d(κ,θ,μ,D,U) →
    Simplified_d(κ,θ,V) → WidthGap_d(κ,D,V) ∧ ¬ Copies_d(κ,V,D)⟫

def widthSeparation : Sentence :=
  ⟨morassTwoWidthSeparation_m,morassTwoWidthSeparation_m_freeClosed⟩

theoremₛ widthSeparation_models (h : M.Models ZFC) : M.SatisfiesSentence widthSeparation := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoWidthSeparation_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D U V hw wk reg kt ot sys v
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  have q := sys.width_gap base kt ot v
  exact ⟨q,q.no_copies base v⟩

theoremₛ widthSeparation_derives : Derives ZFC widthSeparation :=
  of_models (.zf .extensionality) fun _ => widthSeparation_models

theoremₛ widthSeparation_in_L_derives : Derives ZF (inL widthSeparation) :=
  in_L _ fun _ h => widthSeparation_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
