import MorassTwoTailLegs

/-! # Arrows crossing the old endpoint

Below a, every incoming arrow on a new row factors through a.
At and above a, the incoming arrows are exactly the lifted ones.
Quantify over function graphs rather than arbitrary supersets of
composite arrows.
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


set_predicate AcrossTop_d / morassTwoAcrossTop_m (D i a t V k x g) in M :=
  ⟪∃ f h u A S w, Map_d(D,x,a,f) ∧ TailLeg_d(D,i,t,V,i,k,h) ∧
    Cell_d(D,x,u,A) ∧ CopyRank_d(D,i,t,V,k,S,w) ∧ Arrow_d(u,w,g) ∧ Product_d(f,h,g)⟫

set_predicate Incoming_d / morassTwoIncoming_m (D i a t V τ k x g) in M :=
  ⟪AcrossTop_d(D,i,a,t,V,k,x,g) ∨
    ∃ j, Le_d(i,j) ∧ rd_entry0_sat_l(j,x,τ) ∧ TailLeg_d(D,i,t,V,j,k,g)⟫

theoremₛ TailLeg_d.lt (p : TailLeg_d D i t V j k g) : M.mem j k := by
  obtain ⟨_,h⟩ := p
  exact h.1.1

theoremₛ AcrossTop_d.lt (p : AcrossTop_d D i a t V k x g) : M.mem x a := by
  obtain ⟨_,_,_,_,_,_,m,_⟩ := p
  exact m.1

namespace TailPlan
variable (ctx : TailPlan Z κ D H K i a t V b τ)
include ctx

theoremₛ old (xa : M.mem x a) : M.mem x H := ctx.ins.down ctx.ins.last xa

theoremₛ upper (p : Rd_entry_d j x τ) (ij : Le_d i j) : ¬ M.mem x a :=
  (ctx.idx.ax p ij).not_lt Z ((ctx.idx.xb p).ord ctx.idx.ob)

theoremₛ before (xa : M.mem x a) :
    Incoming_d D i a t V τ k x g ↔ AcrossTop_d D i a t V k x g := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨_,ij,p,_⟩)
  · exact h
  exact (ctx.upper p ij xa).elim

theoremₛ after (p : Rd_entry_d j x τ) (ij : Le_d i j) :
    Incoming_d D i a t V τ k x g ↔ TailLeg_d D i t V j k g := by
  refine ⟨?_,fun h => .inr ⟨j,ij,p,h⟩⟩
  rintro (h|⟨_,_,q,e⟩)
  · exact (ctx.upper p ij h.lt).elim
  obtain rfl := ctx.idx.injective p q
  exact e

theoremₛ below (q : Rd_entry_d k y τ) (ik : M.mem i k)
    (e : Incoming_d D i a t V τ k x g) : M.mem x y := by
  rcases e with e|⟨_,_,p,h⟩
  · exact ((ctx.idx.xb q).ord ctx.idx.ob).transitive _
      ((ctx.idx.map.strict ctx.idx.start q).mp ik) _ e.lt
  exact (ctx.idx.map.strict p q).mp h.lt

theoremₛ cross (kh : M.mem k H) (p : Map_d D x a f) (q : TailLeg_d D i t V i k h) :
    ∃ g, AcrossTop_d D i a t V k x g ∧ Product_d f h g := by
  obtain ⟨u,A,cx⟩ := ctx.ins.cell (ctx.old p.1)
  obtain ⟨_,ca⟩ := ctx.ins.width
  obtain ⟨_,r⟩ := ctx.start
  obtain ⟨S,w,s⟩ := ctx.rank kh
  have af := ctx.ins.arrow ctx.ins.last cx ca p
  have ah := q.arrow Z r s
  obtain ⟨g,fn,pr⟩ := composite Z af.fn ah.fn
  exact ⟨g,⟨f,h,u,A,S,w,p,q,cx,s,pr.arrow af ah fn,pr⟩,pr⟩

theoremₛ old_arrow (e : AcrossTop_d D i a t V k x g) (cx : Cell_d D x u A)
    (s : CopyRank_d D i t V k S w) : Arrow_d u w g := by
  have xh := ctx.old e.lt
  obtain ⟨_,_,_,_,_,_,_,_,c,r,h,_⟩ := e
  obtain ⟨rfl,_⟩ := ctx.ins.diag.1.eq xh c cx
  exact (r.width s Z) ▸ h

theoremₛ graph_bound (q : Rd_entry_d k y τ) (ik : M.mem i k)
    (e : Incoming_d D i a t V τ k x g) :
    M.mem x κ ∧ ∀ p, M.mem p g → ∃ l, M.mem l κ ∧ ∃ r, M.mem r κ ∧ KPair_d M p l r := by
  have kh := (ctx.idx.map.fn.bound_l q).1
  obtain ⟨_,w,r⟩ := ctx.rank kh
  have read : ∃ u, M.mem u κ ∧ Arrow_d u w g := by
    rcases e with e|⟨_,_,_,h⟩
    · have xh := ctx.old e.lt
      obtain ⟨u,A,cx⟩ := ctx.ins.cell xh
      exact ⟨u,ctx.narrow _ xh _ _ cx,ctx.old_arrow e cx r⟩
    have jh := ctx.ins.down kh h.lt
    obtain ⟨_,_,s⟩ := ctx.rank jh
    exact ⟨_,ctx.width jh s,h.arrow Z s r⟩
  obtain ⟨_,uk,ag⟩ := read
  refine ⟨ctx.ok.transitive _ ctx.bk _ ((ctx.idx.xb q).below ctx.idx.ob (ctx.below q ik e)),?_⟩
  intro p pg
  obtain ⟨l,lu,z,zw,h⟩ := ag.fn.1 _ pg
  exact ⟨l,ctx.ok.transitive _ uk _ lu,z,ctx.ok.transitive _ (ctx.width kh r) _ zw,h⟩

end TailPlan

end InfinitaryCombinatorics.Jensen.MorassTwo
