import MorassTwoRigidOld

/-! # Rigidity at a limit of stages admitting all left branches

A point or a level missing from the range would already be missing
after taking a common factor with a map covering it. The first factor
ends at an earlier stage. Agreement there forces it to act as the
identity on the coordinates being tested.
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


structure SpanLimit (Z : M.Models ZF) (D N U H k c C : M.Domain) : Prop where
  top : LimitRow Z D U H k c C
  st : Stage Z D N
  bound : NarrowLevels_d U H N
  prev : Spans_d D U k

namespace SpanLimit
variable (ctx : SpanLimit Z D N U H k c C)
include ctx

theoremₛ below (ik : M.mem i k) : M.mem i H :=
  ctx.top.ord.transitive _ ctx.top.mem _ ik

theoremₛ row : Transition_d D U k c := ctx.top.stages.row ctx.top.mem ctx.top.cell

theoremₛ oc : M.IsOrdinal c := ctx.top.stages.ord ctx.top.mem ctx.top.cell

theoremₛ first (ci : Cell_d U i a A) (cj : Cell_d U j b B)
    (l : Leg_d U i k f) (m : Leg_d U i j p) (q : Leg_d U j k g)
    (prod : Vertical_d D a p g f) (xa : M.mem x a) (ya : M.mem y a)
    (e : Level_d f x y) : FixesThrough_d D x p ∧ Level_d g x y := by
  have r := ctx.top.lift ci cj l m q prod
  have jh := ctx.below q.1
  obtain ⟨z,_,xz,zy⟩ := prod.level r.first r.last r.full (.inr xa) e
  have za := (r.last.not_lower Z (ctx.top.stages.ord jh cj) ctx.oc (r.first.lt xa xz) zy).inside r.ord ya
  have h := ctx.prev _ q.1 _ m.1 _ _ _ _ ci cj
  obtain ⟨eq,fix⟩ := h.old ctx.st (ctx.bound _ jh _ _ cj) ctx.top.stages ctx.top.ord jh ci cj m xa za xz
  subst z
  exact ⟨fix,zy⟩

theoremₛ old_levels (ci : Cell_d U i a A) (l : Leg_d U i k f) (xa : M.mem x a)
    (ya : M.mem y a) (xy : Level_d f x y) :
    x = y ∧ ∀ z, M.mem z x → Level_d f z z := by
  have oa := ctx.top.stages.ord (ctx.below l.1) ci
  have em := ctx.row.map ci l
  obtain ⟨F,v⟩ := em.level_map Z oa ctx.oc
  have oy := oa.mem ya
  have hit (z) (zy : M.mem z y) : ∃ r, Rd_entry_d r z F := by
    obtain ⟨u,_,_,_,n,cu,un,hz⟩ :=
      (ctx.row.limit ctx.top.lim).2.1 _ (ctx.oc.transitive _ (em.lt xa xy) _ zy)
    obtain ⟨j,jk,_,_,g,p,q,h,m,t,s,r⟩ :=
      ctx.top.stages.mixed Z ctx.top.ord ctx.top.mem ctx.top.lim ci cu l un
    obtain ⟨_,_,cj⟩ := ctx.top.stages.1.cell (ctx.below jk)
    obtain ⟨fix,e⟩ := ctx.first ci cj l m h s xa ya xy
    obtain ⟨d,db,dz⟩ := (ctx.top.lift cu cj un t h r).level hz
    have eg := ctx.row.map cj h
    have xb := (ctx.prev _ jk _ m.1 _ _ _ _ ci cj).1
    obtain ⟨_,w⟩ := eg.level_map Z (ctx.top.stages.ord (ctx.below jk) cj) ctx.oc
    have dx := (w.arrow.strict (w.entry eg db dz) (w.entry eg
      ((ctx.top.stages.ord (ctx.below jk) cj).transitive _ xb _ xa) e)).mpr zy
    have da := oa.transitive _ xa _ dx
    exact ⟨d,v.entry em da (s.1 _ _ _ (.inr da) (fix.1 _ (.inr dx)) dz)⟩
  obtain ⟨eq,b⟩ := fixed_on_range Z v.arrow oa oy hit (v.entry em xa xy)
  exact ⟨eq,fun _ m => v.level (b _ m)⟩

theoremₛ old_points (ci : Cell_d U i a A) (l : Leg_d U i k f)
    (xa : M.mem x a) (xx : Level_d f x x) (lab : Label_d D x u) : Point_d f x u u := by
  have em := ctx.row.map ci l
  have xn := ctx.st.down (ctx.bound _ (ctx.below l.1) _ _ ci) xa
  refine em.rigid_point ctx.st xn (.inr xa) xx ?_ lab
  intro v lv
  obtain ⟨_,_,_,_,_,w,d,cr,rn,wb,ld,wx,dv⟩ :=
    (ctx.row.limit ctx.top.lim).2.2.1 _ _ (.inr (em.lt xa xx)) lv
  obtain ⟨j,jk,_,_,g,p,q,h,m,t,s,r⟩ :=
    ctx.top.stages.mixed Z ctx.top.ord ctx.top.mem ctx.top.lim ci cr l rn
  obtain ⟨_,_,cj⟩ := ctx.top.stages.1.cell (ctx.below jk)
  obtain ⟨fix,e⟩ := ctx.first ci cj l m h s xa xa xx
  obtain ⟨z,d',zb,ld',zx,dv'⟩ := (ctx.top.lift cr cj rn t h r).point ⟨w,d,wb,ld,wx,dv⟩
  have eg := ctx.row.map cj h
  have ob := ctx.top.stages.ord (ctx.below jk) cj
  have xb := ob.transitive _ (ctx.prev _ jk _ m.1 _ _ _ _ ci cj).1 _ xa
  rcases zb with rfl|zb
  · have eq := eg.level_eq (.inl rfl) zx eg.2.1.1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ em.lt xa xx)).elim
  have eq := eg.injective Z ob zb xb zx e
  subst z
  exact ⟨d',ld',s.2.1 _ _ _ _ _ (.inr xa) ld' (fix.1 _ (.inl rfl))
    (fix.2.1 _ _ (.inl rfl) ld') dv'⟩

theoremₛ old (ci : Cell_d U i a A) (l : Leg_d U i k f)
    (xa : M.mem x a) (ya : M.mem y a) (xy : Level_d f x y) :
    x = y ∧ FixesThrough_d D y f := by
  obtain ⟨eq,all⟩ := ctx.old_levels ci l xa ya xy
  subst x
  have oa := ctx.top.stages.ord (ctx.below l.1) ci
  have fix {z} (zy : Le_d z y) : Level_d f z z :=
    zy.elim (fun e => e.symm ▸ xy) (all z)
  have pts {z} (zy : Le_d z y) := fun u (p : Label_d D z u) =>
    ctx.old_points ci l (zy.inside oa ya) (fix zy) p
  refine ⟨rfl,fun _ h => fix h,fun _ z h => pts h z,?_⟩
  intro u v t vy p
  have uy : Le_d u y := .inr (vy.below (oa.mem ya) p.1)
  exact (ctx.row.map ci l).rigid_image ctx.st
    (ctx.st.down (ctx.bound _ (ctx.below l.1) _ _ ci) (vy.inside oa ya))
    (.inr (vy.inside oa ya)) (fix uy) (fix vy) p (pts uy) (pts vy)

end SpanLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
