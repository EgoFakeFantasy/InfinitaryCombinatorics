import MorassTwoCoincidence
import MorassTwoArrowAction

/-! # Synchronizing the successor splits

Pull a target pair back through the two old branches. Pairs whose
cut is at most the old width already occur on the source row.
The other pairs lie beyond this whole initial segment. Hence the
copied moving branch first moves the image of the old split point.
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


theoremₛ CutAction_d.jumps (act : CutAction_d f c d)
    (ow : M.IsOrdinal w) (ou : M.IsOrdinal u) (Z : M.Models ZF)
    (af : Arrow_d u w f) (p : Rd_entry_d x y f) (o : ¬ M.mem y u)
    (xc : M.mem x c) : M.mem u d := by
  have oy := ow.mem (af.fn.bound_l p).2
  have uy : Le_d u y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ou oy with e|l|l
    · exact .inl e
    · exact .inr l
    exact (o l).elim
  exact (act _).mpr ⟨x,xc,y,p,uy⟩

structure CopyFork (Z : M.Models ZF) (D H i a t V j k u A R S v w : M.Domain) : Prop where
  ins : Insertion Z D H i a t V
  ij : Le_d i j
  kh : M.mem k H
  succ : M.SuccessorOf k j
  cj : Cell_d D j u A
  left : CopyRank_d D i t V j R v
  right : CopyRank_d D i t V k S w

namespace CopyFork
variable (ctx : CopyFork Z D H i a t V j k u A R S v w)
include ctx

theoremₛ jh : M.mem j H := ctx.ins.down ctx.kh ctx.succ.predecessor_mem

theoremₛ ou : M.IsOrdinal u := (ctx.ins.row ctx.jh ctx.cj).1

theoremₛ sub (p : CopyPoint_d D i t V j c y) : CopyPoint_d D i t V k c y := by
  obtain ⟨_,_,ck⟩ := ctx.ins.cell ctx.kh
  obtain ⟨f,_,e,fix,_⟩ := (ctx.ins.row ctx.kh ck).fork ctx.succ ctx.cj
  have leg : Map_d D j k f := ⟨ctx.succ.predecessor_mem,_,_,ck,e⟩
  have cu := ctx.ins.bound ctx.jh ctx.cj p
  exact ctx.ins.forward ctx.kh leg p (CutAction_d.fixed (ctx.ins.arrow ctx.kh ctx.cj ck leg)
    (cu.ord ctx.ou) fun _ m => fix _ (cu.below ctx.ou m))

theoremₛ small (p : CopyPoint_d D i t V k d y) (du : Le_d d u) :
    CopyPoint_d D i t V j d y := by
  obtain ⟨c,h,q,leg,act⟩ := ctx.ins.pull ctx.kh ctx.ij ctx.succ.predecessor_mem p
  obtain ⟨_,_,ck⟩ := ctx.ins.cell ctx.kh
  have ah := ctx.ins.arrow ctx.kh ctx.cj ck leg
  have cu := ctx.ins.bound ctx.jh ctx.cj q
  obtain ⟨f,g,_,fix,_,⟨x,xu,m,z,e,o⟩,cases⟩ := (ctx.ins.row ctx.kh ck).fork ctx.succ ctx.cj
  have point : Fixed_d c h := by
    rcases cases _ (ctx.ins.entry ctx.kh ck leg) with rfl|rfl
    · exact fun _ l => fix _ (cu.below ctx.ou l)
    have cx : Le_d c x := by
      apply Classical.byContradiction
      intro n
      have xc := Le_d.lt_of_not_rev Z (ctx.ou.mem xu) (cu.ord ctx.ou) n
      exact du.not_lt Z ctx.ou (act.jumps (ctx.ins.row ctx.kh ck).1 ctx.ou Z ah e o xc)
    exact fun _ l => m _ (cx.below (ctx.ou.mem xu) l)
  exact (act.unique Z (CutAction_d.fixed ah (cu.ord ctx.ou) point)).symm ▸ q

theoremₛ same (p : AtSlot_d R c y x) : AtSlot_d S c y x := by
  refine ctx.left.initial ctx.right Z (fun m => ctx.sub m) ?_ p
  intro d z e b q r lt
  have du := ctx.ins.bound ctx.jh ctx.cj q
  rcases lt with h|⟨rfl,_⟩
  · exact ctx.small r (.inr (du.below ctx.ou h))
  exact ctx.small r du

theoremₛ fixed (m : Map_d D j k f) (p : CopyMap_d R S v w f g)
    (fix : Fixed_d u f) : Fixed_d v g := by
  intro x xv
  obtain ⟨c,y,l⟩ := ctx.left.from_rank xv
  obtain ⟨_,_,ck⟩ := ctx.ins.cell ctx.kh
  have cu := ctx.ins.bound ctx.jh ctx.cj (ctx.left.read l)
  exact (p.2 _ _).mpr ⟨c,c,y,l,CutAction_d.fixed (ctx.ins.arrow ctx.kh ctx.cj ck m)
    (cu.ord ctx.ou) (fun _ h => fix _ (cu.below ctx.ou h)),ctx.same l⟩

theoremₛ split (m : Map_d D j k f) (p : CopyMap_d R S v w f g)
    (fix : Fixed_d x f) (xy : Rd_entry_d x y f) (o : ¬ M.mem y u)
    (b : Bar_d D i t j R x q) :
    Fixed_d q g ∧ ∃ z, Rd_entry_d q z g ∧ ¬ M.mem z v := by
  obtain ⟨_,_,ck⟩ := ctx.ins.cell ctx.kh
  have af := ctx.ins.arrow ctx.kh ctx.cj ck m
  have ox := ctx.ou.mem (af.fn.bound_l xy).1
  constructor
  · intro r rq
    obtain ⟨c,z,l⟩ := ctx.left.from_rank (ctx.left.1.transitive _ (b.mem ctx.left) _ rq)
    have cx := ctx.ins.before_bar ctx.jh ctx.left b l rq
    exact (p.2 _ _).mpr ⟨c,c,z,l,CutAction_d.fixed af (cx.ord ox)
      (fun _ h => fix _ (cx.below ox h)),ctx.same l⟩
  obtain ⟨c,r,s,_,l⟩ := b
  obtain ⟨d,z,act,e⟩ := RankStep.act ⟨ctx.ins,ctx.kh,ctx.left,ctx.right,m⟩ l
  have ud := act.jumps (ctx.ins.row ctx.kh ck).1 ctx.ou Z af xy o s.predecessor_mem
  refine ⟨z,(p.2 _ _).mpr ⟨c,d,r,l,act,e⟩,fun zv => ?_⟩
  obtain ⟨a',b',l'⟩ := ctx.left.from_rank zv
  obtain ⟨rfl,_⟩ := ctx.ins.slot_unique ctx.kh ctx.right (ctx.same l') e
  exact (ctx.ins.bound ctx.jh ctx.cj (ctx.left.read l')).not_lt Z ctx.ou ud

end CopyFork

end InfinitaryCombinatorics.Jensen.MorassTwo
