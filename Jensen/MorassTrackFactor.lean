import MorassNumberedLine

/-! # One intermediate map for the whole prefix

Copy the smaller hull through the larger chart once. Its image
determines a single intermediate track. Pulling strict order types
back through that chart gives the factorization at every coordinate.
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

theoremₛ Track_d.factor (left : Track_d (pairs Z) ω A D i ξ x h β z X)
    (ctx : Selection Z ω κ θ d T A D)
    (right : Track_d (pairs Z) ω A D j δ y h β z Y) (ij : M.mem i j) :
    ∃ Q, Track_d (pairs Z) ω A D i ξ x j δ y Q ∧
      ∀ a, M.mem a x → ∀ b, TracePair_d D i h β X a b →
        ∃ c, TracePair_d D i j δ Q a c ∧ TracePair_d D j h β Y c b := by
  have r := ctx.raw left.target.selected
  have g := right.crossing
  obtain ⟨_,_,_,_,_,_,win,s,_,relay⟩ := g.project ctx.arc r.sm (ctx.wh r)
    right.visit.1 right.visit.2.1
  have chart := win.chart
  obtain rfl := right.2.2.2.2.2.unique Z (win.tr.to_type Z chart.iso s.2.1)
  have sub := right.visit.2.1.1.transitive _ ij
  obtain ⟨Q,cp⟩ := copy_ex Z chart.iso (g.mono ctx.arc.hierarchy left.crossing sub)
  have v := (relay i sub _ _ cp).mp left.crossing
  obtain ⟨_,t⟩ := trace_type Z s.2.1 Q
  obtain rfl := left.2.2.2.2.2.unique Z (t.pull Z chart.iso win.tr cp)
  refine ⟨Q,⟨left.source,right.source,ij,left.visit.2.1,v,t⟩,?_⟩
  intro a ax b p
  obtain ⟨_,α,u,ab,m⟩ := left.strict ctx p ax
  obtain ⟨_,γ,u',k,ty,_⟩ := p
  obtain rfl := u.injective Z u'
  obtain ⟨ν,n,e⟩ := cp.1 _ m
  have nd := (win.tr.2 _ _ e).mp ab
  have sm := (win.label g.1.1 ab e).mp (ctx.raw u.selected).sm
  obtain ⟨c,w⟩ := ctx.rank (ctx.down right.source.selected nd sm)
  obtain ⟨_,t'⟩ := trace_type Z sm.2.1 Q
  obtain rfl := ty.unique Z (t'.pull Z chart.iso (member_trace chart.iso chart.vt e) cp)
  exact ⟨c,⟨ν,_,w,k,t',.inr ⟨nd,n⟩⟩,(right.prior ctx win u w ab e).1⟩

theoremₛ Network.branch (net : Network Z ω κ θ d T A D G)
    (h : M.Domain) : Branching_d G h := by
  intro i _ j _ ij f g x y z m n e u
  obtain ⟨_,_,_,left,l⟩ := net.at_edge m e
  obtain ⟨_,_,_,right,r⟩ := net.at_edge n u
  obtain rfl := left.target.injective Z right.target
  obtain ⟨_,tr,fac⟩ := left.factor net.toSelection right ij
  obtain ⟨p,mp,xy,read⟩ := net.record tr
  refine ⟨p,mp,xy,?_⟩
  intro a ax b ab
  obtain ⟨c,v,w⟩ := fac _ ax _ ((l _ ax _).mp ab)
  have cy := (tr.strict net.toSelection v ax).1
  exact ⟨c,(read _ _).mpr v,(r _ cy _).mpr w⟩

end InfinitaryCombinatorics.Jensen.Morass
