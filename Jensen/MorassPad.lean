import MorassCutSplit

/-! # Two successor rows above the cofinal part

Padding makes the old width a point. At the subsequent split the
image of the cut is exactly the width of the padding row. The old
positions can be retained by inclusion.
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

set_predicate RigidPause_d / rigidPause_m (D h r u) in M :=
  ⟪∀ g x, Map_d(D,h,r,g) → rd_entry0_sat_l(x,x,g) → Fixed_d(u,g)⟫

theoremₛ Stage.rigid_pause (ctx : Stage Z D n) (rn : M.mem r n)
    (s : M.SuccessorOf r h) (c : Cell_d D h u A) (zu : M.mem z u)
    (min : ∀ x, M.mem x u → ¬ M.mem x z)
    (m : Map_d D h r g) (e : Rd_entry_d z u g) : RigidPause_d D h r u := by
  obtain ⟨_,_,d⟩ := ctx.cell rn
  obtain ⟨f,t,_,fix,_,_,cases⟩ := (ctx.row rn d).fork s c
  have o := (ctx.row (ctx.down rn s.predecessor_mem) c).1
  have no {x} (xu : M.mem x u) (xx : Rd_entry_d x x g) : False := by
    rcases o.compare_eq_l Z.1 xu zu with rfl|l|l
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.value rn m xx e ▸ xu)
    · exact min _ xu l
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (o.transitive _ xu _ ((ctx.strict rn m e xx).mp l))
  have eq : g = t := by
    rcases cases _ (ctx.entry rn d m) with rfl|a
    · exact (no zu (fix _ zu)).elim
    exact a
  subst t
  intro v x p xx
  rcases cases _ (ctx.entry rn d p) with rfl|rfl
  · exact fix
  exact (no ((ctx.arrow rn c d m).fn.bound_l xx).1 xx).elim

structure Padded (Z : M.Models ZF) (D E h r j n u v w d f : M.Domain) : Prop
    extends Stage Z E n where
  pad : M.SuccessorOf r h
  split : M.SuccessorOf j r
  finalStep : M.SuccessorOf n j
  old : ∀ i, M.mem i r → ∀ t B, Cell_d E i t B ↔ Cell_d D i t B
  before : ∃ A, Cell_d E h u A
  middle : ∃ B, Cell_d E r v B
  after : ∃ C, Cell_d E j w C
  cut : M.mem d u
  uv : M.mem u v
  vw : M.mem v w
  move : Map_d E h j f
  fix : Fixed_d d f
  jump : Rd_entry_d d v f
  site : JumpSite_d E h j v
  rigid : RigidPause_d E h r u

theoremₛ Stage.pad (ctx : Stage Z D r) (base : Base Z ω κ)
    (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (width : NarrowLevels_d D r κ) (st : Straighten_d D r)
    (c : Cell_d D h u A) (du : M.mem d u) :
    ∃ E v w f, Padded Z D E h r j n u v w d f ∧
      NarrowLevels_d E n κ ∧ Straighten_d E n := by
  obtain ⟨z,zu,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (ctx.row p.predecessor_mem c).2.1
  obtain ⟨D',v,B,q,a,next,small,past,mq,_,zu',uv⟩ :=
    ctx.successor base p s width c zu
  have dv := (next.row s.predecessor_mem a.last).1.transitive _ uv _ du
  obtain ⟨E,w,C,g,b,stage,narrow,last,mg,fg,e,vw⟩ :=
    next.successor base s t small a.last dv
  have straight := last (past st)
  have jn := t.predecessor_mem
  have rj := s.predecessor_mem
  have hr := p.predecessor_mem
  have rn := stage.down jn rj
  have old (i) (ir : M.mem i r) (l) (L) : Cell_d E i l L ↔ Cell_d D i l L :=
    (b.1 _ ((stage.ord.mem jn).transitive _ rj _ ir) _ _).trans (a.1 _ ir _ _)
  have hu := (old _ hr _ _).mpr c
  have rv := (b.1 _ rj _ _).mpr a.last
  have rigid := stage.rigid_pause rn p hu zu min
    (show Map_d E h r q from ⟨hr,_,_,rv,next.entry rj a.last mq⟩) zu'
  obtain ⟨m,mm,fm⟩ := stage.fixed_map (stage.straight_includes straight) rn hr hu
  obtain ⟨f,mf,prod⟩ := stage.compose jn mm mg
  refine ⟨E,v,w,f,⟨stage,p,s,t,old,⟨A,hu⟩,⟨B,rv⟩,⟨C,b.last⟩,du,uv,vw,mf,?_,
    prod _ _ _ (fm _ du) e,⟨r,s,hr,B,u,A,d,rv,hu,⟨v,B,rv,uv⟩,du,g,mg,e⟩,rigid⟩,
    narrow,straight⟩
  intro x xd
  exact prod _ _ _ (fm _ ((ctx.row hr c).1.transitive _ du _ xd)) (fg _ xd)

namespace Padded
variable (pad : Padded Z D E h r j n u v w d f)
include pad

theoremₛ old_map (m : Map_d D i h g) : Map_d E i h g := by
  obtain ⟨ih,b,A,c,l⟩ := m
  exact ⟨ih,b,A,(pad.old _ pad.pad.predecessor_mem _ _).mpr c,l⟩

theoremₛ transfer (st : Straighten_d E n) (m : Map_d D i h g) : Map_d E i j g :=
  pad.raise_map (pad.straight_includes st) pad.finalStep.predecessor_mem pad.move.1 (pad.old_map m)

theoremₛ move_cut (layout : Addresses_d D h S)
    (ready : ReadyCut_d G D S h F y d) (add : AddsMark_d F y v H) :
    ∀ i, M.mem i h → ∀ g x k a, Recorded_d G i h g → Rd_entry_d x y g →
      Located_d S i x k a → CutLift_d E S H j i k g x y a v := by
  intro i ih g x k a m e b
  obtain ⟨t,mt,ad,read,gaps⟩ := ready _ ih _ _ _ _ m e b
  have lift : CutLift_d E S F h i k g x y a d := ⟨t,pad.old_map mt,ad,read,gaps⟩
  exact lift.split pad.toStage pad.finalStep.predecessor_mem pad.move pad.fix pad.jump add
    fun _ tx _ kd => (layout.order ih kd b).1.mp tx

end Padded

theoremₛ Padded.retain (pad : Padded Z D E h r j n u v w d f)
    (st : Straighten_d E n) (lift : LiftsInto_d G D S h h F) :
    LiftsInto_d G E S h j F := by
  intro i ih g x y k a b m e t z
  obtain ⟨q,mq,l⟩ := lift i ih _ _ _ _ _ _ m e t z
  exact ⟨q,pad.transfer st mq,l⟩

theoremₛ Padded.place (pad : Padded Z D E h r j n u v w d f)
    (st : Straighten_d E n) (layout : Addresses_d D h S)
    (lift : LiftsInto_d G D S h h F)
    (ready : ReadyCut_d G D S h F y d)
    (o : M.IsOrdinal y) (s : M.SuccessorOf z y) (a : Arrow_d y u F) :
    ∃ H, Arrow_d z w H ∧ AddsMark_d F y v H ∧ LiftsInto_d G E S h j H := by
  obtain ⟨_,after⟩ := pad.after
  obtain ⟨H,r,add⟩ := add_mark Z (pad.row pad.finalStep.predecessor_mem after).1
    pad.vw a o pad.uv s
  refine ⟨H,r,add,?_⟩
  intro i ih g x t k b c m e kb tc
  rcases (add _ _).mp tc with d|⟨rfl,rfl⟩
  · obtain ⟨p,mp,bc,read,gaps⟩ := pad.retain st lift i ih _ _ _ _ _ _ m e kb d
    exact ⟨p,mp,bc,read.extend add,gaps.extend add⟩
  exact pad.move_cut layout ready add i ih g x k b m e kb

end InfinitaryCombinatorics.Jensen.Morass
