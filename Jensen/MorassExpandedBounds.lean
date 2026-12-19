import MorassActiveCut

/-! # Expanding the seed but keeping only visible instructions

Every finite parameter in the expanded hull was already available
before some visible instruction. The original reflected bounds for
the single generating parameter p therefore suffice for every new
parameter.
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

theoremₛ common_predecessor (Z : M.Models ZF) (ord : Order W s) (reach : Reach_d W s X r)
    (op : OpenCut W r) (a : Earlier_d W r v) (b : Earlier_d W r t) :
    ∃ e, M.mem e s ∧ On_d e X ∧ ∃ u, Pred_d W s e u ∧
      M.MemberSubset v u ∧ M.MemberSubset t u := by
  have seg := reach.seg ord
  have one {v} (old : Earlier_d W r v) :
      ∃ e, M.mem e s ∧ On_d e X ∧ ∃ u, Pred_d W s e u ∧ M.MemberSubset v u := by
    obtain ⟨d,dr,nd⟩ := old.2
    obtain ⟨e,es,hit,de⟩ := active_above ord reach op dr
    obtain ⟨u,pred⟩ := pred_ex Z W s e
    refine ⟨e,es,hit,u,pred,?_⟩
    intro f fv
    have fs := seg.1 _ (old.1.1 _ fv)
    have fd := old.1.before (ord.sub seg.1) fv dr nd
    exact (pred _).mpr ⟨fs,ord.trans fs (seg.1 _ dr) es fd de⟩
  rcases a.1.compare (ord.sub seg.1) b.1 with l|l
  · obtain ⟨e,es,on',u,pred,k⟩ := one b
    exact ⟨e,es,on',u,pred,sub_comp l k,k⟩
  obtain ⟨e,es,on',u,pred,k⟩ := one a
  exact ⟨e,es,on',u,pred,k,sub_comp l k⟩

structure Expanded (Z : M.Models ZF) (ω U B W s κ β p i X r Y : M.Domain) : Prop where
  src : Basis Z ω U B W s
  small : ReflectingHull_d (pairs Z) ω U B W s κ β p i X
  reach : Reach_d W s X r
  op : OpenCut W r
  wide : Hull_d U B r κ p p Y
  bo : M.IsOrdinal β
  kb : M.mem κ β
  ik : M.mem i κ
  fp : Finite_d (pairs Z) ω p

namespace Expanded
variable (ctx : Expanded Z ω U B W s κ β p i X r Y)
include ctx

theoremₛ sub : M.MemberSubset X Y :=
  (ctx.reach.hull Z ctx.src.ord ctx.small.1).seed_mono ctx.wide
    ((ctx.bo.mem ctx.kb).transitive _ ctx.ik)

theoremₛ bound (old : Earlier_d W r v)
    (fin : Finite_d (pairs Z) ω q) (qy : M.MemberSubset q Y)
    (zb : M.mem z β) (zy : M.mem z Y) :
    ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b ∧ Fix_d B v β q b := by
  obtainₛ a, ins := ⟪q ∪ {z}⟫
  have ay : M.MemberSubset a Y := fun t m =>
    ((ins _).mp m).elim (qy t) (fun e => e.symm ▸ zy)
  obtain ⟨t,H,prev,k,ah⟩ := cut_capture (ctx.src.cut (ctx.reach.seg ctx.src.ord).1)
    ctx.op ctx.wide (ZF.finite_insert_l (pairs Z) Z ctx.src.hw fin ins) ay
  obtain ⟨e,es,on',u,pred,vu,tu⟩ :=
    common_predecessor Z ctx.src.ord ctx.reach ctx.op old prev
  obtain ⟨b,bb,kb,bx,T,c,f⟩ := ctx.small.2.2.2.before ctx.src es on' pred ctx.fp
    ctx.small.1.2.1.2.1 ctx.kb ctx.small.2.1
  have hit := k.2.2 T ⟨sub_comp ((ctx.bo.mem bb).transitive _ kb) c.1,
    c.2.1,c.2.1,c.2.2.2.1,c.2.2.2.2.mono tu⟩
  have at' := sub_comp ah hit
  have qt : M.MemberSubset q T := fun t m => at' _ ((ins t).mpr (.inl m))
  exact ⟨b,bb,bx,f _ zb (at' _ ((ins _).mpr (.inr rfl))),
    T,⟨c.1,qt,qt,c.2.2.2.1,c.2.2.2.2.mono vu⟩,f⟩

theoremₛ cofinal (zb : M.mem z β) (zy : M.mem z Y) :
    ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b := by
  obtain ⟨e,er⟩ := ctx.op.ne
  obtain ⟨v,pred⟩ := pred_ex Z W r e
  obtain ⟨b,bb,bx,zb',_⟩ := ctx.bound
    (pred.earlier (ctx.src.ord.sub (ctx.reach.seg ctx.src.ord).1) er)
    ctx.fp ctx.wide.2.1.2.1 zb zy
  exact ⟨b,bb,bx,zb'⟩

theoremₛ reflects_between (xt : M.MemberSubset X T) (ty : M.MemberSubset T Y) :
    ReflectedBounds_d (pairs Z) ω B W r β T := by
  intro q fin sub z zb zt v req
  have old : Earlier_d W r v := by
    rcases req with empty|⟨e,er,_,pred⟩
    · obtain ⟨e,er⟩ := ctx.op.ne
      exact ⟨⟨fun x m => (empty x m).elim,fun x m => (empty x m).elim⟩,e,er,empty e⟩
    exact pred.earlier (ctx.src.ord.sub (ctx.reach.seg ctx.src.ord).1) er
  obtain ⟨b,bb,bx,zb',f⟩ := ctx.bound old fin (sub_comp sub ty) zb (ty _ zt)
  exact ⟨b,bb,zb',xt _ bx,f⟩

theoremₛ reflects : ReflectedBounds_d (pairs Z) ω B W r β Y :=
  ctx.reflects_between ctx.sub (sub_id _)

end Expanded

end InfinitaryCombinatorics.Jensen.Morass
