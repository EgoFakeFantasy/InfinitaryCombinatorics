import MorassComparisonTop

/-! # Cofinal nodes see isolated predecessors arbitrarily high

Given a bound take the first predecessor row above it. Any still
earlier comparison into that node would compose, so no such row
can be above the bound. This argument needs no continuity axiom.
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

set_predicate NodeLaws_d / nodeLaws_m (G h) in M :=
  ⟪(∀ i ∈ h, ∀ f x y, Recorded_d(G,i,h,f) → rd_entry0_sat_l(x,y,f) →
      ∀ a ∈ x, (∃ b ∈ y, rd_entry0_sat_l(a,b,f)) ∧
        ∀ b, rd_entry0_sat_l(a,b,f) → b ∈ y) ∧
    ∀ i ∈ h, ∀ l ∈ i, ∀ v x y, Incoming_d(G,l,v,i,x) → Incoming_d(G,i,x,h,y) →
      Incoming_d(G,l,v,h,y)⟫

theoremₛ SegmentTable_d.node_laws (tab : SegmentTable_d (pairs Z) ω κ θ B G)
    (rows : NodeRows Z κ θ B) (hw : M.IsOmega ω) (o : M.IsOrdinal h) : NodeLaws_d G h := by
  constructor
  · intro i _ f x y m e a ax
    obtain ⟨_,_,_,s,d⟩ := tab.restrict rows m e
    obtain ⟨b,by',t⟩ := s.get ax
    refine ⟨⟨b,by',d _ _ t⟩,?_⟩
    intro v av
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := (tab _ _ _).mp m
    exact (p.strict av e).mp ax
  rintro i ih l li v x y ⟨f,m,e⟩ ⟨g,n,d⟩
  obtain ⟨lv,_,_,s,_⟩ := tab.restrict rows m e
  obtain ⟨_,hy,_,t,_⟩ := tab.restrict rows n d
  obtain ⟨r,p,_⟩ := s.compose t hw ((o.mem ih).transitive _ li)
  exact ⟨r,(tab _ _ _).mpr ⟨o.transitive _ ih _ li,_,_,lv,hy,p⟩,p.endpoint⟩

theoremₛ CofinalNode_d.isolated (c : CofinalNode_d G h y)
    (Z : M.Models ZF) (law : NodeLaws_d G h) (o : M.IsOrdinal h) (lh : M.mem l h) :
    ∃ i, M.mem i h ∧ M.mem l i ∧ ∃ x, Incoming_d G i x h y ∧ ¬ CofinalNode_d G i x := by
  obtainₛ A,read := ⟪i ∈ h | l ∈ i ∧ ∃ x, Incoming_d(G,i,x,h,y)⟫
  obtain ⟨j,jh,lj,d⟩ := c l lh
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j,(read _).mpr ⟨jh,lj,d⟩⟩
  obtain ⟨ih,li,x,e⟩ := (read i).mp m
  refine ⟨i,ih,li,x,e,?_⟩
  intro frequent
  obtain ⟨k,ki,lk,a,s⟩ := frequent _ li
  exact min k ((read k).mpr ⟨o.transitive _ ih _ ki,lk,a,law.2 _ ih _ ki _ _ _ s e⟩) ki

/-- In the row after padding the new point is the old width.
Its predecessor was already a point before padding. -/
set_predicate JumpSite_d / jumpSite_m (D i k a) in M :=
  ⟪∃ r, Formula.satisfies_isSuccessor_iff(k,r) ∧ i ∈ r ∧
    ∃ B v C d, Cell_d(D,r,a,B) ∧ Cell_d(D,i,v,C) ∧ Pt_d(D,r,v) ∧
      d ∈ v ∧ Edge_d(D,r,d,k,a)⟫

set_predicate SplitSites_d / splitSites_m (G D h S) in M :=
  ⟪∀ i ∈ h, ∀ x k a, Located_d(S,i,x,k,a) → ¬ CofinalNode_d(G,i,x) →
    JumpSite_d(D,i,k,a)⟫

theoremₛ JumpSite_d.pause (b : JumpSite_d D i k a) (ctx : Stage Z D h)
    (inc : Inclusions_d D h) (hp : Path_d D h p) (ka : Rd_entry_d k a p) :
    ∃ r, M.mem r h ∧ M.mem i r ∧ ∃ v C d,
      Cell_d D i v C ∧ Pt_d D r v ∧ Rd_entry_d i d p ∧ Rd_entry_d r d p := by
  obtain ⟨r,s,ir,_,v,C,d,_,c,t,dv,e⟩ := b
  have kh := hp.idx ka
  have rk := s.predecessor_mem
  have rh := ctx.down kh rk
  obtain ⟨b,rb⟩ := hp.get rh
  obtain rfl := ctx.uniq kh (hp.edge rk rb ka) e
  obtain ⟨g,m,fix⟩ := ctx.fixed_map inc rh ir c
  obtain ⟨x,ix⟩ := hp.get (ctx.down rh ir)
  obtain rfl := ctx.uniq rh (hp.edge ir ix rb) ⟨g,m,fix _ dv⟩
  exact ⟨r,rh,ir,v,C,_,c,t,ix,rb⟩

end InfinitaryCombinatorics.Jensen.Morass
