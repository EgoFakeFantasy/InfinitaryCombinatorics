import MorassTwoCentreFactors

/-! # One table of compatible arrows over a club

At each cut i the earlier endpoints have supremum i, but the
endpoint at i exceeds i. Separate the distinguished codes out of
the one incoming registry at κ. Both kinds of exhaustion are
eventual along this same table.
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


set_predicate JumpAt_d / morassTwoJumpAt_m (U κ i) in M :=
  ⟪i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧ CofinalRows_d(U,i,i) ∧
    ∀ a A, Cell_d(U,i,a,A) → i ∈ a⟫

set_predicate Spine_d / morassTwoSpine_m (D U κ K Q) in M :=
  ⟪Oc_club_d(κ,K) ∧
    (∀ i ∈ K, JumpAt_d(U,κ,i) ∧ ∃ e, rd_entry0_sat_l(i,e,Q) ∧
      Centred_d(D,U,κ,i,e) ∧ ∀ t, rd_entry0_sat_l(i,t,Q) → Same_d(e,t)) ∧
    (∀ i e, rd_entry0_sat_l(i,e,Q) → i ∈ K) ∧
    (∀ i j e t, i ∈ j → rd_entry0_sat_l(i,e,Q) → rd_entry0_sat_l(j,t,Q) →
      ∃ r, Centre_d(D,U,j,i,r) ∧ Product_d(r,t,e)) ∧
    (∀ z t, Leg_d(D,z,κ,t) → ∃ j ∈ κ, ∀ i e, j ∈ i → rd_entry0_sat_l(i,e,Q) →
      ∃ r, Leg_d(D,z,i,r) ∧ Product_d(r,e,t)) ∧
    ∀ v, Label_d(D,κ,v) → ∃ j ∈ κ, ∀ i e, j ∈ i → rd_entry0_sat_l(i,e,Q) →
      ∃ u, rd_entry0_sat_l(u,v,e)⟫

theoremₛ JumpAt_d.discontinuous (p : JumpAt_d U κ i)
    (Z : M.Models ZF) (ci : Cell_d U i a A) : ¬ CofinalRows_d U i a := by
  intro h
  obtain ⟨j,ji,b,B,cj,ib⟩ := h.2 _ (p.2.2.2 _ _ ci)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i
    (p.2.1.1.transitive _ (p.2.2.1.1 _ ji _ _ cj) _ ib)

namespace HighRow
variable (ctx : HighRow Z ω κ D N U H θ C)
include ctx

theoremₛ jump (p : ExactCut_d U κ i) : JumpAt_d U κ i := by
  obtain ⟨_,a,A,f,ci,_,ia,_⟩ := ctx.centre p
  have ih := ctx.down p.1
  refine ⟨p.1,p.2.1,⟨p.2.2.1,?_⟩,fun _ _ c =>
    (ctx.diagram.stages.1.eq ih ci c).1 ▸ ia⟩
  intro y yi
  obtain ⟨j,ji,yj⟩ := p.2.1.2.2 _ yi
  have jh := ctx.diagram.ord.transitive _ ih _ ji
  obtain ⟨b,B,cj⟩ := ctx.diagram.stages.1.cell jh
  have jb := ctx.diagram.spans.dominates Z ctx.diagram.ord ctx.diagram.stages jh cj
  exact ⟨j,ji,b,B,cj,jb.below (ctx.diagram.stages.ord jh cj) yj⟩

theoremₛ spine : ∃ K Q, Spine_d D U κ K Q := by
  obtain ⟨K,club,cut⟩ := ctx.club
  obtain ⟨w,A,ck⟩ := ctx.diagram.low.cell ctx.kn
  obtainₛ Q, tab := ⟪p ∈ A | ∃ i ∈ K, ∃ e, kpair_sat_l(p,i,e) ∧ Centre_d(D,U,κ,i,e)⟫
  have read {i e} : Rd_entry_d i e Q ↔ M.mem i K ∧ Centre_d D U κ i e := by
    constructor
    · rintro ⟨p,d,h⟩
      obtain ⟨_,_,m,_,d',s⟩ := (tab _).mp h
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M d d'
      exact ⟨m,s⟩
    rintro ⟨m,p⟩
    obtain ⟨z,d,u⟩ := ctx.diagram.low.entry ctx.kn ck p.leg
    exact ⟨z,d,(tab _).mpr ⟨u,i,m,e,d,p⟩⟩
  have at_cut {i e} (h : Rd_entry_d i e Q) : Centred_d D U κ i e :=
    (read.mp h).2.centred ctx.diagram ctx.mem
  refine ⟨K,Q,club,?_,fun _ _ h => (read.mp h).1,?_,?_,?_⟩
  · intro i m
    obtain ⟨e,p⟩ := ctx.centre (cut _ m)
    have q := p.centred ctx.diagram ctx.mem
    exact ⟨ctx.jump (cut _ m),e,read.mpr ⟨m,p⟩,q,fun _ h => ctx.centre_eq q (read.mp h).2⟩
  · exact fun _ _ _ _ ij p q => ctx.triangle (at_cut p) (at_cut q) ij
  · intro z t l
    obtain ⟨j,m,p⟩ := ctx.tail_factors l
    exact ⟨j,m,fun _ _ ji h => p _ ji _ (at_cut h)⟩
  intro v l
  obtain ⟨j,m,p⟩ := ctx.tail_points l
  exact ⟨j,m,fun _ _ ji h => p _ ji _ (at_cut h)⟩

end HighRow

end InfinitaryCombinatorics.Jensen.MorassTwo
