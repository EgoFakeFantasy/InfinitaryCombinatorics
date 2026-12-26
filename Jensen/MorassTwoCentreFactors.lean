import MorassTwoCentre
import MorassTwoAtlas

/-! # Coherence and exhaustion at the distinguished lower level

Factoring a leg which hits κ gives a map between the two source
indices themselves. It is a genuine upper map and implements the
lower triangle. Every single arrow into κ factors through the
distinguished arrow at all sufficiently late cuts.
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


theoremₛ Centre_d.leg (q : Centre_d D U κ i e) : Leg_d D i κ e := by
  obtain ⟨_,_,_,_,_,_,_,r⟩ := q
  exact r.1

namespace HighRow
variable (ctx : HighRow Z ω κ D N U H θ C)
include ctx

theoremₛ triangle (p : Centred_d D U κ i e) (q : Centred_d D U κ j t)
    (ij : M.mem i j) : ∃ r, Centre_d D U j i r ∧ Product_d r t e := by
  obtain ⟨a,A,h,ci,l,ia,ik,s⟩ := p.1
  have jk := q.1.leg.1
  have jh := ctx.down jk
  obtain ⟨b,B,cj⟩ := ctx.diagram.stages.1.cell jh
  obtain ⟨f,g,m,n,prod⟩ := (ctx.row.triple ij jk ci).2 _ l
  have v := ctx.top.lift ci cj l m n prod
  obtain ⟨x,_,ix,xk⟩ := prod.level v.first v.last v.full (.inr ia) ik
  obtain ⟨eq,b'⟩ := q.2 _ _ _ _ cj n (v.first.lt ia ix) xk
  subst x
  have fix := (ctx.diagram.fixes_factors ctx.mem ci cj ctx.cell m n l prod
    (.inr ia) s.2.1.1).1
  obtain ⟨r,_,_,a'⟩ := ctx.diagram.first_move jh ci m (.inr ia) fix ix ij
  obtain ⟨d,leg,mul⟩ := ctx.diagram.low.compose ctx.kn a'.1 b'.1
  have em := v.first.cut v.ord (.inr ia) ix
  have left := a'.multiply b' em (prod.cut v.ord (.inr ia)) ctx.diagram.low ctx.kn leg mul
  have eq := ctx.centre_eq p ⟨a,A,h,ci,l,ia,ik,left⟩
  exact ⟨r,⟨a,A,f,ci,m,ia,ix,a'⟩,eq.symm ▸ mul⟩

theoremₛ factor_at (p : Centred_d D U κ i e)
    (ci : Cell_d U i a A) (l : Leg_d U i κ f)
    (hit : HitArrow_d D a f z κ t) :
    ∃ r, Leg_d D z i r ∧ Product_d r e t := by
  obtain ⟨x,y,r,ya,b,xz,yk,h⟩ := hit
  have em := ctx.row.map ci l
  have y' : M.mem y a := by
    rcases ya with rfl|m
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (em.level_eq (.inl rfl) yk em.2.1.1 ▸ ctx.high)).elim
    exact m
  obtain ⟨eq,c⟩ := p.2 _ _ _ _ ci l y' yk
  subst y
  have oa := ctx.diagram.stages.ord (ctx.down l.1) ci
  have xa := oa.transitive _ y' _ b.1
  have eq := em.level_eq (.inr xa) xz (c.2.1.1 _ b.1)
  subst z
  refine ⟨r,b,?_⟩
  intro u v w uv vw
  obtain ⟨lu,lv⟩ := ctx.diagram.low.bounds (ctx.diagram.low.down ctx.kn l.1) b uv
  exact em.2.2.2 _ _ _ _ _ _ _ _ ya b uv h (c.2.1.2.1 _ b.1 _ lu) (c.2.2 _ _ lv vw)

theoremₛ tail_factors (t' : Leg_d D z κ t) :
    ∃ j, M.mem j κ ∧ ∀ i, M.mem j i → ∀ e, Centred_d D U κ i e →
      ∃ r, Leg_d D z i r ∧ Product_d r e t := by
  obtain ⟨j,jk,_,_,_,x,y,r,cj,l,h⟩ :=
    (ctx.row.limit ctx.base.lim).2.2.2 _ _ _ (.inr ctx.high) t'
  refine ⟨j,jk,?_⟩
  intro i ji e p
  have ik := p.1.leg.1
  obtain ⟨_,_,ci⟩ := ctx.diagram.stages.1.cell (ctx.down ik)
  obtain ⟨_,_,m,n,v⟩ := (ctx.row.triple ji ik cj).2 _ l
  exact ctx.factor_at p ci n ((ctx.top.lift cj ci l m n v).arrow ⟨x,y,r,h⟩)

theoremₛ tail_points (v' : Label_d D κ v) :
    ∃ j, M.mem j κ ∧ ∀ i, M.mem j i → ∀ e, Centred_d D U κ i e →
      ∃ u, Rd_entry_d u v e := by
  have st := ctx.diagram.low
  obtain ⟨x,t,l,xv⟩ := st.reaches ctx.kn _ ctx.base.wk v v'
  obtain ⟨j,jk,all⟩ := ctx.tail_factors l
  refine ⟨j,jk,?_⟩
  intro i ji e p
  obtain ⟨_,m,v⟩ := all _ ji _ p
  obtain ⟨_,_,uv⟩ := st.mid ctx.kn m p.1.leg l v xv
  exact ⟨_,uv⟩

end HighRow

end InfinitaryCombinatorics.Jensen.MorassTwo
