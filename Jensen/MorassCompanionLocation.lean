import MorassCutContinuity

/-! # Moving the endpoint without changing the strict trace

Condense the expanded hull. Because its trace on β is an initial
segment, this collapse fixes each ordinal used by the small hull.
One more application of the reflected bounds recovers the first
location at the new endpoint.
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

namespace Expanded
variable (ctx : Expanded Z ω U B W s κ β p i X r Y)
include ctx

theoremₛ move (H : Hierarchy Z ω A) (g : Level_d A U L B W E)
    (seg : Seg_d W E s) (kl : M.IsLimitOrdinal κ)
    (std : Standard_d (pairs Z) ω U L B s κ p) (o : M.IsOrdinal δ)
    (read : ∀ x, M.mem x δ ↔ M.mem x β ∧ M.mem x Y) :
    ∃ V N D R F t m j Q, Location_d (pairs Z) ω A δ V N D R F t ∧
      Standard_d (pairs Z) ω V N D t κ m ∧
      ReflectingHull_d (pairs Z) ω V D R t κ δ m i Q ∧
      (∀ x, M.mem x δ ∧ M.mem x Q ↔ M.mem x β ∧ M.mem x X) ∧
      Condensed Z ω U B W r κ p Y κ V D R t m j ∧
      FixedBy_d j δ ∧ Reduct Y V j L B W r N D R t := by
  have rs := ctx.reach.seg ctx.src.ord
  have cl := ctx.wide.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,l,_,st,a⟩ :=
    H.collapse g (seg.trans rs) ctx.wide.1 cl.1 cl.2
  obtain ⟨m,cp⟩ := copy_ex Z a.sy.iso ctx.wide.2.1.2.1
  have dst := H.good l
  have cc : Condensed Z ω U B W r κ p Y κ V D R t m j :=
    ⟨ctx.src.cut rs.1,dst.toBasis.cut st.1,kl,sub_id _,ctx.wide,
      fun _ m _ => m,a.sy,a.base,dst.tr,cp⟩
  have fix := fixes_transitive Z a.sy.iso dst.tr o.transitive
    (show M.MemberSubset δ Y from fun _ h => ((read _).mp h).2)
  have kd := (read _).mpr ⟨ctx.kb,ctx.sub _ ctx.small.2.1⟩
  have tr : OrdinalTrace_d j V β δ := by
    refine ⟨fix.copy.right a.sy.iso,?_⟩
    intro x y e
    constructor
    · intro xb
      have xd := (read _).mpr ⟨xb,(a.sy.iso.function.bound_l e).1⟩
      exact (Transitions.value_unique a.sy.iso.function (fix _ xd) e) ▸ xd
    intro yd
    obtain rfl := a.sy.iso.injective _ _ _ e (fix _ yd)
    exact ((read _).mp yd).1
  have bounds := ctx.reflects.image ctx.src.hw a.sy a.base dst.tr cl.1 cl.2 tr
    (copies_all a.sy.iso)
  have gen := cc.standard a.order rs.1 std
  have loc := bounds.location H l st o tr.1 kd gen.1
  have seed := cc.id.sub (kl.1.transitive _ ctx.ik)
  obtain ⟨Q,xq,hq⟩ := (cc.mirror (projects_all ..)).copy_hull Z seed.copy cp cp
    (ctx.reach.hull Z ctx.src.ord ctx.small.1) ctx.sub cc.dst.base.shut cc.dst.top.shut
  have at' := ctx.small.2.2.2.restrict rs
  have bd := at'.image ctx.src.hw a.sy a.base dst.tr cl.1 cl.2 tr xq
  have mq := (xq.at_edge a.sy.iso (fix _ kd)).mp ctx.small.2.1
  have cut x (xk : M.mem x κ) (m : M.mem x Q) :=
    ctx.small.2.2.1 _ xk ((xq.at_edge a.sy.iso (cc.id _ xk)).mpr m)
  refine ⟨V,N,D,R,F,t,m,j,Q,loc,gen,⟨hq,mq,cut,bd⟩,?_,cc,fix,a⟩
  intro x
  constructor
  · rintro ⟨xd,m⟩
    exact ⟨((read _).mp xd).1,(xq.at_edge a.sy.iso (fix _ xd)).mpr m⟩
  rintro ⟨xb,m⟩
  have xd := (read _).mpr ⟨xb,ctx.sub _ m⟩
  exact ⟨xd,(xq.at_edge a.sy.iso (fix _ xd)).mp m⟩

end Expanded

end InfinitaryCombinatorics.Jensen.Morass
