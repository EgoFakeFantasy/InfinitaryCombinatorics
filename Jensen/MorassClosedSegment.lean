import MorassReadingProducts

/-! # Comparison maps on closed ordinal segments

Normalize both endpoints. In particular the definition of a segment at
an earlier point is independent of the rest of the chart.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Segment_d / segmentMap_m (ω i x j y f) in M using I :=
  ⟪∃ u v, Formula.satisfies_isOrdinal_iff(u) ∧ Formula.satisfies_isOrdinal_iff(v) ∧
    Formula.satisfies_isSuccessor_iff(u,x) ∧ Formula.satisfies_isSuccessor_iff(v,y) ∧
    Arrow_d(u,v,f) ∧ rd_entry0_sat_l(x,y,f) ∧ TraceRead_d(ω,j,i,f)⟫

theoremₛ same_successor (Z : M.Models ZF) (sx : M.SuccessorOf s x) (tx : M.SuccessorOf t x) :
    s = t :=
  Z.1.eq_of_same_members _ _ fun z => (sx z).trans (tx z).symm

theoremₛ TraceRead_d.segment (r : TraceRead_d (pairs Z) ω j i f)
    (o : M.IsOrdinal u) (l : M.IsOrdinal v) (p : Arrow_d u v f)
    (xy : Rd_entry_d x y f) :
    ∃ g, Segment_d (pairs Z) ω i x j y g ∧ ∀ a b, Rd_entry_d a b g → Rd_entry_d a b f := by
  let I := pairs Z
  obtain ⟨s,so,sx⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (o.mem (p.fn.bound_l xy).1)
  obtain ⟨t,to',ty⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (l.mem (p.fn.bound_l xy).2)
  obtainₛ g, fn, edge := ⟪a ∈ s ↦ b ∈ t | rd_entry0_sat_l(a,b,f)⟫ using I
  case total =>
    intro a m
    rcases pred_cases Z sx m with rfl|ax
    · exact ⟨_,xy⟩
    exact p.get (o.transitive _ (p.fn.bound_l xy).1 _ ax)
  case unique => exact fun _ _ _ _ h k => p.eq h k
  case bound =>
    intro a b m ab
    rcases pred_cases Z sx m with rfl|ax
    · exact (p.eq xy ab) ▸ ty.predecessor_mem
    exact (ty _).mpr (.inl ((p.strict ab xy).mp ax))
  have sub : ∀ a b, Rd_entry_d a b g → Rd_entry_d a b f :=
    fun a b e => ((edge a b).mp e).2
  have q : Arrow_d s t g := ⟨fn0_of_function_l (ZF.modelsKP Z) fn,
    fun _ _ _ _ e d => p.strict (sub _ _ e) (sub _ _ d)⟩
  exact ⟨g,⟨s,t,so,to',sx,ty,q,(edge _ _).mpr ⟨sx.predecessor_mem,xy⟩,
    r.restrict p q so sub⟩,sub⟩

namespace Segment_d

theoremₛ endpoint (p : Segment_d (pairs Z) ω i x j y f) : Rd_entry_d x y f := by
  obtain ⟨_,_,_,_,_,_,_,e,_⟩ := p
  exact e

theoremₛ get (p : Segment_d (pairs Z) ω i x j y f) (ax : M.mem a x) :
    ∃ b, M.mem b y ∧ Rd_entry_d a b f := by
  obtain ⟨_,_,_,_,sx,_,q,xy,_⟩ := p
  obtain ⟨b,e⟩ := q.get ((sx _).mpr (.inl ax))
  exact ⟨b,(q.strict e xy).mp ax,e⟩

theoremₛ cut (p : Segment_d (pairs Z) ω i x j y f) (ab : Rd_entry_d a b f) :
    ∃ g, Segment_d (pairs Z) ω i a j b g ∧ ∀ s t, Rd_entry_d s t g → Rd_entry_d s t f := by
  obtain ⟨_,_,u,v,_,_,q,_,r⟩ := p
  exact r.segment u v q ab

theoremₛ unique (p : Segment_d (pairs Z) ω i x j z f)
    (q : Segment_d (pairs Z) ω i y j z g) (hw : M.IsOmega ω) : x = y ∧ f = g := by
  obtain ⟨_,_,u,_,sx,_,a,xz,r⟩ := p
  obtain ⟨_,_,v,_,ty,_,b,yz,s⟩ := q
  obtain ⟨e,h⟩ := r.agree s hw a b u v xz yz
  change x = y at e
  subst y
  obtain rfl := same_successor Z sx ty
  refine ⟨rfl,graph_eq Z a.fn b.fn ?_⟩
  intro l t w lt lw
  rcases pred_cases Z sx (a.fn.bound_l lt).1 with rfl|lx
  · exact (a.eq lt xz).trans (b.eq yz lw)
  exact b.eq (h _ lx _ lt) lw

theoremₛ compose (p : Segment_d (pairs Z) ω i x j y f)
    (q : Segment_d (pairs Z) ω j y k z g) (hw : M.IsOmega ω) (ij : M.MemberSubset i j) :
    ∃ h, Segment_d (pairs Z) ω i x k z h ∧ Product_d f g h := by
  obtain ⟨_,_,u,_,sx,sy,a,xy,r⟩ := p
  obtain ⟨_,_,_,w,ty,tz,b,yz,s⟩ := q
  obtain rfl := same_successor Z sy ty
  obtain ⟨h,fn,t⟩ := composite Z a.fn b.fn
  have c := t.arrow a b fn
  exact ⟨h,⟨_,_,u,w,sx,tz,c,t _ _ _ xy yz,r.product s hw ij a b c t⟩,t⟩

theoremₛ cancel (p : Segment_d (pairs Z) ω i x k z f)
    (q : Segment_d (pairs Z) ω j y k z g) (hw : M.IsOmega ω) (ij : M.MemberSubset i j) :
    ∃ h, Segment_d (pairs Z) ω i x j y h ∧ Product_d h g f := by
  obtain ⟨_,_,u,_,sx,sz,a,xz,r⟩ := p
  obtain ⟨_,_,v,_,ty,tz,b,yz,s⟩ := q
  obtain rfl := same_successor Z sz tz
  obtain ⟨h,c,t,e,d,_⟩ := r.cancel s hw ij a b u v xz yz sx u
  exact ⟨h,⟨_,_,u,v,sx,ty,c,e,d⟩,t⟩

end Segment_d

end InfinitaryCombinatorics.Jensen.Morass
