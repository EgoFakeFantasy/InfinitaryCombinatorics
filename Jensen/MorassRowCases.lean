import MorassLineStep

/-! # All cases of a narrow comparison row

A row has a possibly empty cofinal part and at most one remaining
point. Only that last point needs a cut. The same two physical
successors are used also when every point is cofinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate DelayCase_d / delayCase_m (G h y) in M :=
  ⟪(∃ t, t ∈ y) ∧ ∃ i x g, LastSource_d(G,h,y,i,x,g) ∧ SingleValued_d(g) ∧
    Formula.satisfies_isOrdinal_iff(x) ∧ ContinuousEnd_d(g,x,y) ∧ Delayed_d(G,h,i,g,x)⟫

set_predicate RowDemand_d / rowDemand_m (G h z) in M :=
  ⟪LivePart_d(G,h,z) ∨ ∃ y, Formula.satisfies_isSuccessor_iff(z,y) ∧
    LivePart_d(G,h,y) ∧ (DirectCut_d(G,h,y) ∨ DelayCase_d(G,h,y))⟫

set_predicate PlacedRow_d / placedRow_m (G D E h S r j z H w) in M :=
  ⟪RowPlacement_d(G,D,E,h,S,j,z,H,w) ∧
    (∀ x b, rd_entry0_sat_l(x,b,H) → ¬ CofinalNode_d(G,h,x) → JumpSite_d(E,h,j,b)) ∧
    ∃ u A, Cell_d(E,h,u,A) ∧ RigidPause_d(E,h,r,u)⟫

theoremₛ RowPlacement_d.last (put : RowPlacement_d G D E h S j z H w)
    (sy : M.SuccessorOf z y) (live : LivePart_d G h y)
    (yv : Rd_entry_d y v H) (site : JumpSite_d E h j v)
    (c : Cell_d E h u A) (rigid : RigidPause_d E h r u) (Z : M.Models ZF) :
    PlacedRow_d G D E h S r j z H w := by
  have rank := put.2.2.1
  refine ⟨put,?_,u,A,c,rigid⟩
  intro x b xb no
  rcases pred_cases Z sy (rank.fn.bound_l xb).1 with rfl|xy
  · exact rank.eq yv xb ▸ site
  exact (no (live.2 _ xy).1).elim

namespace RowBase
variable (row : RowBase Z ω κ G D h S)
include row

theoremₛ live_row (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (zk : M.mem z κ) (live : LivePart_d G h z) :
    ∃ E H w, Stage Z E n ∧ NarrowLevels_d E n κ ∧ Straighten_d E n ∧
      PlacedRow_d G D E h S r j z H w := by
  obtain ⟨B,u,A,F,app,stage,narrow,st,rank,lift,stall⟩ := row.line_step p live zk
  obtain ⟨d,du⟩ := (stage.row p.predecessor_mem app.last).2.1
  obtain ⟨E,v,w,_,pad,size,straight⟩ := stage.pad row.base p s t narrow st app.last du
  obtain ⟨C,wc⟩ := pad.after
  have wo := (pad.row t.predecessor_mem wc).1
  have arr := rank.weaken wo (wo.transitive _ pad.vw _ pad.uv)
  refine ⟨E,F,w,pad.toStage,size,straight,⟨?_,pad.after,arr,pad.retain straight lift,
    pad.retain_stall straight rank stall⟩,?_,u,A,(pad.old _ p.predecessor_mem _ _).mpr app.last,pad.rigid⟩
  · intro i ih a C
    exact (pad.old _ (pad.in_pad ih) _ _).trans (app.1 _ ih _ _)
  intro x b xb no
  exact (no (live.2 _ (rank.fn.bound_l xb).1).1).elim

theoremₛ direct_row (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (zk : M.mem z κ) (sy : M.SuccessorOf z y)
    (live : LivePart_d G h y) (direct : DirectCut_d G h y) :
    ∃ E H w, Stage Z E n ∧ NarrowLevels_d E n κ ∧ Straighten_d E n ∧
      PlacedRow_d G D E h S r j z H w := by
  have yk := row.base.ord.transitive _ zk _ sy.predecessor_mem
  obtain ⟨B,u,A,F,app,stage,narrow,st,rank,lift,stall⟩ := row.line_step p live yk
  have prev := app.copies
  have loc := row.prep.1
  obtain ⟨d,du,ready,cut⟩ := direct.with_stall stage p.predecessor_mem st
    (prev.prepared row.prep) (prev.gaps loc row.gaps) row.law row.agreeAt app.last live.1 rank lift
    (prev.stall row.ord loc row.old) stall
  obtain ⟨E,H,v,w,_,pad,size,straight,arr,add,all⟩ := ready.place stage row.base p s t narrow st
    (prev.addresses loc) app.last du live.1 sy rank lift
  have put : RowPlacement_d G D E h S j z H w := by
    refine ⟨?_,pad.after,arr,all,pad.place_stall straight rank stall cut add⟩
    intro i ih a C
    exact (pad.old _ (pad.in_pad ih) _ _).trans (app.1 _ ih _ _)
  exact ⟨E,H,w,pad.toStage,size,straight,put.last sy live ((add _ _).mpr (.inr ⟨rfl,rfl⟩))
    pad.site ((pad.old _ p.predecessor_mem _ _).mpr app.last) pad.rigid Z⟩

theoremₛ place (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (zk : M.mem z κ) (demand : RowDemand_d G h z) :
    ∃ E H w, Stage Z E n ∧ NarrowLevels_d E n κ ∧ Straighten_d E n ∧
      PlacedRow_d G D E h S r j z H w := by
  rcases demand with live|⟨y,sy,live,direct|⟨ne,i,x,g,src,fn,xo,cof,delay⟩⟩
  · exact row.live_row p s t zk live
  · exact row.direct_row p s t zk sy live direct
  obtain ⟨Q,read⟩ := threads_ex Z G D h S y
  obtain ⟨k,a,ka⟩ := row.prep.2.2.2 _ src.1 _ _ ⟨g,src.2.1,src.2.2.1⟩
  have fan : Fan Z G D h S y Q i k g x a :=
    ⟨⟨row.toStage,row.prep,⟨live.1,ne,live.2⟩,read⟩,row.law,row.old,row.st,src.1,
      src.2.1,src.2.2.1,ka,fn,xo,cof,delay⟩
  obtain ⟨E,H,v,w,_,_,stage,size,straight,put,yv,site,c,rigid⟩ :=
    fan.place row.lim row.base row.hk row.width row.sites row.rigid row.gaps row.agreeAt src p s t sy
  exact ⟨E,H,w,stage,size,straight,put.last sy live yv site c rigid Z⟩

end RowBase

end InfinitaryCombinatorics.Jensen.Morass
