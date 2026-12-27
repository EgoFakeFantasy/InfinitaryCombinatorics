import MorassTwoPending

/-! # Comparison maps between unfinished entrances

A comparison fixes the initial segment below the first pending
input at its source. Its image has no omissions above the images
of pending inputs at the target. One such target input suffices
for uniqueness by the ordinary straight-map theorem.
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

set_predicate RangeBound_d / morassTwoRangeBound_m (D b f) in M :=
  ⟪∃ z, Pt_d(D,b,z) ∧ ∀ x y, rd_entry0_sat_l(x,y,f) → Le_d(y,z)⟫

set_predicate GrowingMap_d / morassTwoGrowingMap_m (D i X a b s t f) in M :=
  ⟪Map_d(D,i,a,s) ∧ Map_d(D,i,b,t) ∧ Map_d(D,a,b,f) ∧ Product_d(s,f,t) ∧
    Gains_d(X,s,t) ∧ RangeBound_d(D,b,f) ∧
    (∀ q p, NextGap_d(X,s,q) → rd_entry0_sat_l(q,p,s) → Fixed_d(p,f)) ∧
    ∀ x y, Pending_d(X,t,x) → rd_entry0_sat_l(x,y,t) → Straight_d(f,y)⟫

structure GrowingMap (D i X a b s t f : M.Domain) : Prop where
  src : Map_d D i a s
  dst : Map_d D i b t
  leg : Map_d D a b f
  mul : Product_d s f t
  gain : Gains_d X s t
  bounded : RangeBound_d D b f
  fixed : ∀ {q p}, NextGap_d X s q → Rd_entry_d q p s → Fixed_d p f
  clear : ∀ {x y}, Pending_d X t x → Rd_entry_d x y t → Straight_d f y

theoremₛ growingMap_iff :
    GrowingMap_d D i X a b s t f ↔ GrowingMap D i X a b s t f := by
  constructor
  · rintro ⟨u,v,l,m,g,d,e,c⟩
    exact ⟨u,v,l,m,g,d,fun {_ _} => e _ _,fun {_ _} => c _ _⟩
  intro h
  exact ⟨h.src,h.dst,h.leg,h.mul,h.gain,h.bounded,fun _ _ => h.fixed,fun _ _ => h.clear⟩

namespace GrowingMap
variable (edge : GrowingMap D i X a b s t f)
include edge

theoremₛ copy (same : Copies_d N D E) (o : M.IsOrdinal N)
    (bn : M.mem b N) : GrowingMap E i X a b s t f := by
  obtain ⟨z,⟨_,_,c,m⟩,l⟩ := edge.bounded
  exact ⟨same.leg (o.transitive _ bn _ edge.leg.1) edge.src,same.leg bn edge.dst,
    same.leg bn edge.leg,edge.mul,edge.gain,⟨z,⟨_,_,(same _ bn _ _).mpr c,m⟩,l⟩,edge.fixed,edge.clear⟩

theoremₛ unique (st : Stage Z D N) (bn : M.mem b N)
    (labels : EntranceLabels_d D i X) (more : ∃ x, Pending_d X t x)
    (u : GrowingMap D i X a b s t g) : f = g := by
  obtain ⟨x,p⟩ := more
  obtain ⟨_,xy⟩ := st.get bn edge.dst (labels _ p.1)
  obtain ⟨_,xv,vy⟩ := st.mid bn edge.src edge.leg edge.dst edge.mul xy
  obtain ⟨_,xw,wy⟩ := st.mid bn u.src u.leg u.dst u.mul xy
  obtain rfl := st.value (st.down bn edge.leg.1) edge.src xv xw
  exact st.straight_unique bn edge.leg u.leg vy wy (edge.clear p xy) (u.clear p xy)

theoremₛ freezes (st : Stage Z D N) (bn : M.mem b N)
    (labels : EntranceLabels_d D i X) (more : ∃ x, Pending_d X t x)
    (u : GrowingMap D i X b c t r g) : Freezes_d f g := by
  obtain ⟨q,p⟩ := next_gap Z more
  obtain ⟨_,qp⟩ := st.get bn edge.dst (labels _ p.1.1)
  obtain ⟨_,_,ep⟩ := st.mid bn edge.src edge.leg edge.dst edge.mul qp
  obtain ⟨_,_,d⟩ := st.cell bn
  intro x y xy z zy miss
  have o := (st.row bn d).1
  have zw := o.transitive _ (st.point bn d (st.bounds bn edge.leg xy).2) _ zy
  rcases o.compare_eq_l Z.1 zw (st.point bn d (st.bounds bn edge.leg ep).2) with eq|l|l
  · exact (miss ⟨_,eq.symm ▸ ep⟩).elim
  · exact u.fixed p qp _ l
  exact (miss (edge.clear p.1 qp _ _ _ xy l zy)).elim

end GrowingMap

end InfinitaryCombinatorics.Jensen.MorassTwo
