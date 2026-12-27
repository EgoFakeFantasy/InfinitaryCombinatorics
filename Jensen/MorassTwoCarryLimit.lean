import MorassTwoCarryRoom
import MorassTwoScheduledStep

/-! # Coherent arrows to the new row

At every marked source a single graph sends each label to the
rank of its path. Collect these graphs in an internal registry.
They commute with the chosen maps, and together hit every label of
the new row, even after omitting any bounded set of marked rows.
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

set_predicate LimitArrows_d / morassTwoLimitArrows_m (F θ S R U) in M :=
  ⟪(∀ i ∈ S, ∃ f, rd_entry0_sat_l(i,f,U)) ∧
    (∀ i f, rd_entry0_sat_l(i,f,U) → i ∈ S ∧ Map_d(F,i,θ,f)) ∧
    (∀ i f g, rd_entry0_sat_l(i,f,U) → rd_entry0_sat_l(i,g,U) → Same_d(f,g)) ∧
    (∀ i j f g t, Map_d(R,i,j,f) → rd_entry0_sat_l(j,g,U) →
      rd_entry0_sat_l(i,t,U) → Product_d(f,g,t)) ∧
    ∀ y, Pt_d(F,θ,y) → ∀ l ∈ θ, ∃ i ∈ S, l ∈ i ∧
      ∃ f x, rd_entry0_sat_l(i,f,U) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate TransportRegistry_d / morassTwoTransportRegistry_m (D θ S R T A U) in M :=
  ⟪∀ i f, rd_entry0_sat_l(i,f,U) ↔ (i ∈ S ∧ rd_entry0_sat_l(i,f,A) ∧
    Records_d(D,θ,S,R,T,i,f))⟫

theoremₛ transport_registry (Z : M.Models ZF) (D θ S R T A : M.Domain) :
    ∃ U, TransportRegistry_d D θ S R T A U := by
  let I := pairs Z
  obtainₛ X, one := ⟪⋃A⟫
  obtainₛ W, two := ⟪⋃X⟫
  obtainₛ U, _rel, read := ⟪i, f ∈ W | i ∈ S ∧ rd_entry0_sat_l(i,f,A) ∧
    Records_d(D,θ,S,R,T,i,f)⟫ using I
  refine ⟨U,fun i f => (read i f).trans ⟨fun h => h.2.2,fun h => ?_⟩⟩
  have b := rd_entry_bound_l one two h.2.1
  exact ⟨b.1,b.2,h⟩

structure TransportRow (Z : M.Models ZF) (D θ S R P T F J w A : M.Domain) : Prop
    extends Transport Z D θ S R where
  rowBounds : RowBounds_d D S R
  paths : Carriers_d D θ S R P
  num : Numbered Z D θ P T w
  top : Stage Z F J
  tj : M.mem θ J
  add : Append_d D θ F w A
  read : ∀ i f, Rd_entry_d i f A ↔ Gate_d D θ P T w i f

namespace TransportRow
variable (ctx : TransportRow Z D θ S R P T F J w A)
include ctx

theoremₛ record (is' : M.mem i S) :
    ∃ f, Rd_entry_d i f A ∧ Records_d D θ S R T i f := by
  obtain ⟨_,g,r⟩ := ctx.record_gate ctx.rowBounds ctx.paths ctx.num is'
  exact ⟨_,(ctx.read _ _).mpr g,r⟩

theoremₛ rank (is' : M.mem i S) (s : Records_d D θ S R T i f)
    (r : Rd_entry_d i f A) (xy : Rd_entry_d x y f) :
    ∃ p, Rider_d D θ S R i p ∧ Rd_entry_d i x p ∧ Rd_entry_d p y T := by
  have it := ctx.sub _ is'
  obtain ⟨_,_,c⟩ := ctx.cell it
  have a := ((ctx.read _ _).mp r).arrow ctx.num c
  obtain ⟨p,h,ix⟩ := ctx.carried is' ⟨_,_,c,(a.fn.bound_l xy).1⟩
  obtain ⟨_,py⟩ := ctx.num.image ((ctx.paths p).mpr ⟨i,h⟩)
  exact ⟨p,h,ix,a.eq (s _ _ _ h ix py) xy ▸ py⟩

theoremₛ arrows (reg : TransportRegistry_d D θ S R T A U) : LimitArrows_d F θ S R U := by
  have total {i} (m : M.mem i S) : ∃ f, Rd_entry_d i f U := by
    obtain ⟨_,a,b⟩ := ctx.record m
    exact ⟨_,(reg _ _).mpr ⟨m,a,b⟩⟩
  refine ⟨fun _ => total,?_,?_,?_,?_⟩
  · intro i f e
    obtain ⟨l,r,_⟩ := (reg _ _).mp e
    exact ⟨l,ctx.sub _ l,_,_,ctx.add.last,r⟩
  · intro i f g a b
    obtain ⟨l,r,s⟩ := (reg _ _).mp a
    obtain ⟨_,r',s'⟩ := (reg _ _).mp b
    obtain ⟨_,_,c⟩ := ctx.cell (ctx.sub _ l)
    have af := ((ctx.read _ _).mp r).arrow ctx.num c
    have ag := ((ctx.read _ _).mp r').arrow ctx.num c
    apply graph_eq Z af.fn ag.fn
    intro x y z xy xz
    obtain ⟨_,h,d,t⟩ := ctx.rank l s r xy
    exact ag.eq (s' _ _ _ h d t) xz
  · intro i j f g t m d e x y z xy yz
    obtain ⟨js,rg,sg⟩ := (reg _ _).mp d
    obtain ⟨is',_,st⟩ := (reg _ _).mp e
    obtain ⟨p,h,jy,pz⟩ := ctx.rank js sg rg yz
    obtain ⟨_,ix⟩ := h.1.get (ctx.sub _ is')
    obtain rfl := ctx.uniq (ctx.sub _ js) (h.1.edge m.1 ix jy) ⟨_,ctx.leg is' js m,xy⟩
    exact st _ _ _ (h.pull ctx.toTransport is' m jy xy) ix pz
  intro y pt l lt
  obtain ⟨p,mp,py⟩ := ctx.num.preimage (ctx.top.point ctx.tj ctx.add.last pt)
  obtain ⟨i,h⟩ := (ctx.paths p).mp mp
  obtain ⟨j,js,ij,lj⟩ := ctx.high (ctx.sub _ h.2.1) lt
  obtain ⟨_,a⟩ := total js
  obtain ⟨_,jx⟩ := h.1.get (ctx.sub _ js)
  exact ⟨j,js,lj,_,_,a,((reg _ _).mp a).2.2 _ _ _ (h.later ctx.toTransport js ij) jx py⟩

end TransportRow

end InfinitaryCombinatorics.Jensen.MorassTwo
