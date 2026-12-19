import MorassNumberedCompanion

/-! # Passing the common visit to a continuous endpoint

Continuity in rank coordinates gives cofinal raw visits. The larger
crossing sees these same labels. Their selected projections are
cofinal below its projected endpoint, so that endpoint is selected.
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

theoremₛ Selection.keep_cofinal (ctx : Selection Z ω κ θ d T A D)
    (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (jh : M.mem j h) (x : Crossing_d (pairs Z) ω A h β j X)
    (freq : ∀ z, M.mem z β → ∃ α, M.mem α β ∧ M.mem α X ∧ M.mem z α ∧
      SmallLimit_d (pairs Z) ω h α ∧ HitFrom_d (pairs Z) ω A D j h α) :
    HitFrom_d (pairs Z) ω A D j h β := by
  obtain ⟨_,_,_,_,_,_,m,_⟩ := freq _ r.sm.1
  have sj := (ctx.raw m).1
  obtain ⟨_,_,_,_,_,δ,win,s,_⟩ := x.project ctx.arc r.sm (ctx.wh r) jh sj.2.1
  have c := win.chart
  refine ⟨δ,(ctx.read _ _).mpr ⟨ctx.project r x sj.1 sj.2.1 jh win s,?_⟩,
    jh,sj.2.1,X,x,win.tr.to_type Z c.iso s.2.1⟩
  intro γ gd sm
  obtain ⟨α,ab,_,e⟩ := win.tr.back c.iso gd
  obtain ⟨η,eb,ex,ae,u,ν,n,v⟩ := freq _ ab
  obtain ⟨ξ,_,b⟩ := win.tr.forward c.iso eb ex
  have k := x.at_label win jh sj.2.1 s.2.1 eb b u
  obtain rfl := v.unique ctx.arc k
  exact ctx.before n ((c.mem e b).mp ae) sm

theoremₛ Network.continuous (net : Network Z ω κ θ d T A D G)
    (tr : Track_d (pairs Z) ω A D i δ x h β y X) (lim : M.IsLimitOrdinal x)
    (read : ∀ t, M.mem t x → ∀ b, Rd_entry_d t b f ↔ TracePair_d D i h β X t b)
    (cont : ContinuousEnd_d f x y) (jh : M.mem j h) (ij : M.mem i j)
    (hits : CommonVisit_d G h f x j) : VisitsAt_d G h y j := by
  have r := net.raw tr.target.selected
  have yl : M.IsLimitOrdinal y := by
    obtain ⟨t,tx⟩ := lim.2.1
    obtain ⟨b,_,by'⟩ := tr.back net.toSelection tx
    refine ⟨tr.target.ord,⟨b,by'⟩,?_⟩
    intro z zy
    obtain ⟨_,_,a,m,_,v⟩ := cont z zy
    exact ⟨a,m,v⟩
  have freq (z) (zb : M.mem z β) : ∃ α, M.mem α β ∧ M.mem α X ∧ M.mem z α ∧
      SmallLimit_d (pairs Z) ω h α ∧ HitFrom_d (pairs Z) ω A D j h α := by
    obtain ⟨η,eb,ze,n⟩ := net.dense tr.target yl zb
    obtain ⟨v,u⟩ := net.rank n
    obtain ⟨t,tx,b,_,e,vb⟩ := cont _ ((u.lt Z tr.target).mp eb)
    obtain ⟨_,α,w,ab,ax⟩ := tr.strict net.toSelection ((read _ tx _).mp e) tx
    have za := (r.sm.2.1.mem ab).transitive _ ((u.lt Z w).mpr vb) _ ze
    exact ⟨α,ab,ax,za,(net.raw w.selected).sm,(net.visit_iff w).mp (hits _ tx _ e)⟩
  have visits : FrequentBelow_d (pairs Z) ω A h β X j := by
    intro z zb
    obtain ⟨α,ab,ax,za,sm,_,_,_,_,V,k,_⟩ := freq _ zb
    exact ⟨α,ab,ax,za,sm,V,k⟩
  have hl := r.1.2.1
  obtain ⟨Y,sub,k⟩ := tr.crossing.continuous net.arc r.sm (net.wh r) hl tr.visit.1
    ((hl.1.mem jh).transitive _ ij) jh visits
  apply (net.visit_iff tr.target).mpr
  apply net.keep_cofinal r jh k
  intro z zb
  obtain ⟨α,ab,ax,u⟩ := freq _ zb
  exact ⟨α,ab,sub _ ax,u⟩

theoremₛ Network.limits (net : Network Z ω κ θ d T A D G)
    (h : M.Domain) : PrefixLimits_d G h := by
  intro i _ x y f m e
  obtain ⟨_,_,_,tr,read⟩ := net.at_edge m e
  exact ⟨net.single m,tr.source.ord,fun lim =>
    ⟨net.companion tr lim read,fun c _ => net.continuous tr lim read c⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
