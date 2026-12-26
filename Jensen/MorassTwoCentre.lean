import MorassTwoExactCuts

/-! # The distinguished arrow into the lower level κ

At an exact cut i every embedding hitting κ does so at i.
All of them restrict to the same left branch through i. This
identifies an actual lower arrow, independent of the chosen hit.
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


set_predicate Centre_d / morassTwoCentre_m (D U κ i e) in M :=
  ⟪∃ a A f, Cell_d(U,i,a,A) ∧ Leg_d(U,i,κ,f) ∧ i ∈ a ∧
    Level_d(f,i,κ) ∧ Left_d(D,i,κ,e,f)⟫

set_predicate Centred_d / morassTwoCentred_m (D U κ i e) in M :=
  ⟪Centre_d(D,U,κ,i,e) ∧
    ∀ a A f x, Cell_d(U,i,a,A) → Leg_d(U,i,κ,f) → x ∈ a → Level_d(f,x,κ) →
    Same_d(x,i) ∧ Left_d(D,i,κ,e,f)⟫

theoremₛ Centre_d.centred (q : Centre_d D U κ i e)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem κ H) : Centred_d D U κ i e := by
  refine ⟨q,?_⟩
  obtain ⟨a,A,f,ci,l,ia,ik,r,fix,t⟩ := q
  intro b B g x c m xb xk
  obtain ⟨rfl,rfl⟩ := ctx.stages.1.eq (ctx.ord.transitive _ kh _ l.1) ci c
  obtain ⟨eq,p⟩ := ctx.stages.agreement Z ctx.ord kh
    _ l.1 _ _ _ _ _ _ _ ci l m ia xb ik xk
  subst x
  have fixed : FixLevels_d i g := fun _ z => p.1 _ _ (.inr z) (fix.1 _ z)
  exact ⟨rfl,r,ctx.full_fixed kh ci m (.inr ia) fixed,
    fun _ _ lab w => p.2.1 _ _ _ (.inl rfl) lab (t _ _ lab w)⟩

namespace HighRow
variable (ctx : HighRow Z ω κ D N U H θ C)
include ctx

theoremₛ preimage (cut : ExactCut_d U κ i) (ci : Cell_d U i a A)
    (l : Leg_d U i κ f) (xa : M.mem x a) (xk : Level_d f x κ) :
    x = i ∧ FixLevels_d i f := by
  have oi := cut.2.1.1
  have oa := ctx.diagram.stages.ord (ctx.down cut.1) ci
  have em := ctx.row.map ci l
  have ix := em.level_rank Z oi oa xa fun t ti => by
    have tk := ctx.base.ord.transitive _ cut.1 _ ti
    exact ctx.top.pair_below ci l xa xk tk ((cut.2.2.2 _ tk).mpr ti)
  have before (r) (rx : M.mem r x) : M.mem r i ∧ Level_d f r r := by
    have ra := oa.transitive _ xa _ rx
    obtain ⟨t,_,rt,_⟩ := em.fn.level (.inr ra)
    have tk := em.2.1.2.1 _ _ _ _ rx (.inr xa) rt xk
    have ti := (cut.2.2.2 t tk).mp ⟨a,A,f,ci,l,⟨x,xa,xk⟩,r,ra,rt⟩
    have ta := oa.transitive _ (ix.inside oa xa) _ ti
    obtain ⟨rfl,_⟩ := ctx.diagram.old ctx.mem ci l ra ta rt
    exact ⟨ti,rt⟩
  have xi := Le_d.of_sub Z (oa.mem xa) oi (fun _ m => (before _ m).1)
  exact ⟨xi.antisymm Z oi ix,fun _ m => (before _ (ix.below (oa.mem xa) m)).2⟩

theoremₛ centre (cut : ExactCut_d U κ i) : ∃ e, Centre_d D U κ i e := by
  obtain ⟨t,ti⟩ := cut.2.1.2.1
  obtain ⟨a,A,f,ci,l,⟨x,xa,xk⟩,_⟩ :=
    (cut.2.2.2 _ (ctx.base.ord.transitive _ cut.1 _ ti)).mpr ti
  obtain ⟨eq,fix⟩ := ctx.preimage cut ci l xa xk
  subst x
  obtain ⟨e,_,_,q⟩ := ctx.diagram.first_move ctx.mem ci l (.inr xa) fix xk cut.1
  exact ⟨e,a,A,f,ci,l,xa,xk,q⟩

theoremₛ centre_eq (p : Centred_d D U κ i e) (q : Centre_d D U κ i t) : e = t := by
  obtain ⟨a,A,f,ci,l,ia,ik,g,_,s⟩ := q
  obtain ⟨_,r,_,h⟩ := p.2 _ _ _ _ ci l ia ik
  have st := ctx.diagram.low
  obtain ⟨_,_,x⟩ := st.cell (st.down ctx.kn l.1)
  obtain ⟨_,_,y⟩ := st.cell ctx.kn
  refine graph_eq Z (st.arrow ctx.kn x y r).fn (st.arrow ctx.kn x y g).fn ?_
  intro u v w uv uw
  have a' := (st.bounds ctx.kn r uv).1
  exact (ctx.row.map ci l).point_eq (.inr ia) a' (h _ _ a' uv) (s _ _ a' uw)

end HighRow

end InfinitaryCombinatorics.Jensen.MorassTwo
