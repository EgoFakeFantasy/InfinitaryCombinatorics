import MorassTwoInitialRanks
import MorassTwoReferenceTests

/-! # The first path beyond the constant tails

A path is at rank at least θ precisely when it has arbitrarily
large values. This can be tested along any cofinal set of coordinates.
For an induced diagram the test can be made on just one old mark.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate Climbs_d / morassTwoClimbs_m (θ p) in M :=
  ⟪∀ α ∈ θ, ∃ i x, rd_entry0_sat_l(i,x,p) ∧ α ∈ x⟫

theoremₛ Position_d.climb_along (h : Position_d D θ p β) (base : Base Z ω θ)
    (d : Diagram_d D θ) (n : NarrowLevels_d D θ θ) (l : Le_d θ β)
    (m : M.mem α θ) : ∃ k, M.mem k θ ∧ ∀ i, M.mem i θ → M.mem k i →
      ∀ x, Rd_entry_d i x p → M.mem α x := by
  have hp := h.path
  obtain ⟨_,_,_,b,u⟩ := h
  have ctx := b.numbered base d hp
  have ab := l.below (b.2.1.mem (ctx.level u)) m
  obtain ⟨q,_,v⟩ := ctx.preimage (b.2.1.transitive _ (ctx.level u) _ ab)
  have k : Position_d D θ q α := ⟨_,_,_,b,v⟩
  obtain ⟨j,_,_,r⟩ := (ctx.order v u).mpr ab
  obtain ⟨w,wt,jw,aw⟩ := higher Z base.lim (hp.idx r.2.1) m
  refine ⟨w,wt,?_⟩
  intro i it wi x ix
  have inc := (base.ord.mem it).transitive _ wi
  exact (r.later ctx.toStage k.path hp (inc _ jw) (k.stable base d n m it (inc _ aw)) ix).lt

theoremₛ Position_d.climbs_iff (h : Position_d D θ p β) (base : Base Z ω θ)
    (d : Diagram_d D θ) (n : NarrowLevels_d D θ θ) : Climbs_d θ p ↔ Le_d θ β := by
  constructor
  · intro climbs
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) base.ord (h.ordinal Z) with eq|l|l
    · exact .inl eq
    · exact .inr l
    obtain ⟨i,x,u,bx⟩ := climbs _ l
    obtain ⟨j,jt,ij,bj⟩ := higher Z base.lim (h.path.idx u) l
    obtain ⟨f,a,r⟩ := h.path.edge ij u (h.stable base d n l jt bj)
    have st : Stage Z D θ := ⟨base.ord,d⟩
    obtain ⟨_,_,c⟩ := st.cell (h.path.idx u)
    obtain ⟨_,_,e⟩ := st.cell jt
    exact (not_below_input Z (st.arrow jt c e a) (st.row (h.path.idx u) c).1 r bx).elim
  intro l α m
  obtain ⟨k,kt,t⟩ := h.climb_along base d n l m
  obtain ⟨i,it,ki⟩ := base.lim.2.2 _ kt
  obtain ⟨x,u⟩ := h.path.get it
  exact ⟨i,x,u,t i it ki x u⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ClimbingMark_d / morassTwoClimbingMark_m (κ θ S) in M using I :=
  ⟪∃ D U V L i a u X, OpenProjection_d(κ,θ,D,U,V,L) ∧ X ⊆ S ∧
    Oc_stationary_d(θ,X) ∧ MarkBranch_d(D,U,V,κ,θ,i,a,u,X) ∧
    ∀ α ∈ θ, ∃ x ∈ X, TallMark_d(D,U,V,κ,i,u,x,α)⟫

end

theoremₛ climbing_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (stat : Oc_stationary_d θ S) :
    ClimbingMark_d (pairs Z) κ θ S ↔ Reachable_d (pairs Z) κ θ θ := by
  have t := (base.next ht).2
  constructor
  · rintro ⟨D,U,V,L,i,a,u,X,b,_,s,r,h⟩
    have top := (openProjection_iff Z).mp b
    obtain ⟨R,E,A,g⟩ := top.induce_regular base
    have ctx : PanelLimit Z D κ U V κ L θ R E := ⟨⟨top.toLimitProjection,g.1⟩,g.2.1⟩
    obtain ⟨p,hp,c⟩ := ctx.marked_path r
    obtain ⟨P,T,w,book⟩ := path_book t ctx.diagram hp
    obtain ⟨β,v⟩ := (book.listing Z).get hp
    have k : Position_d E θ p β := ⟨P,T,w,book,v⟩
    apply Reachable_d.down (Z := Z) ⟨D,U,V,L,R,E,A,p,b,g,k⟩
    apply (k.climbs_iff t ctx.diagram (top.panel_bounds base ht g).2.2).mp
    intro α m
    obtain ⟨δ,dt,ad⟩ := t.lim.2.2 _ m
    obtain ⟨x,l,e⟩ := h _ dt
    obtain ⟨y,j,xy⟩ := c _ l
    have dy := (ctx.tall_iff (s.1 _ l) j (t.ord.mem dt)).mp e
    exact ⟨x,y,xy,dy.below (path_value_ord ctx.stage hp xy) ad⟩
  rintro ⟨D,U,V,L,R,E,A,p,b,g,k⟩
  have top := (openProjection_iff Z).mp b
  have ctx : PanelLimit Z D κ U V κ L θ R E := ⟨⟨top.toLimitProjection,g.1⟩,g.2.1⟩
  obtain ⟨i,a,u,X,m,s,r,c⟩ := ctx.stationary_one base ht top.lowRows stat k.path
  refine ⟨D,U,V,L,i,a,u,X,b,m,s,r,?_⟩
  intro α l
  obtain ⟨j,jt,e⟩ := k.climb_along t ctx.diagram (top.panel_bounds base ht g).2.2 (.inl rfl) l
  obtain ⟨x,v,jx⟩ := r.1 j jt
  obtain ⟨y,h,xy⟩ := c x v
  exact ⟨x,v,(ctx.tall_iff (s.1 _ v) h (t.ord.mem l)).mpr (.inr (e x (s.1 _ v) jx y xy))⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
