import MorassLimitBranches

/-! # Visits are closed at limit heights

A label captured in the limit hull is captured at every sufficiently
late seed. Downward closure in the smaller rows then witnesses the
selection criterion at the limiting height.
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

theoremₛ Crossing_d.lower_hit (x : Crossing_d (pairs Z) ω A h β j X)
    (ctx : Selection Z ω κ θ d T A D) (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (hit : HitFrom_d (pairs Z) ω A D j h β) (ab : M.mem α β) (ax : M.mem α X)
    (sm : SmallLimit_d (pairs Z) ω h α) : HitFrom_d (pairs Z) ω A D j h α := by
  obtain ⟨δ,n,jh,jl,Y,y,u⟩ := hit
  obtain rfl := x.unique ctx.arc.hierarchy y
  obtain ⟨_,_,_,_,_,_,win,s,_⟩ := x.project ctx.arc r.sm (ctx.wh r) jh jl
  obtain rfl := u.unique Z (win.tr.to_type Z win.chart.iso s.2.1)
  obtain ⟨γ,gd,e⟩ := win.tr.forward win.chart.iso ab ax
  exact ⟨γ,ctx.down n gd ((win.label x.1.1 ab e).mp sm),
    x.at_label win jh jl s.2.1 ab e sm⟩

theoremₛ Selection.limit_hit (ctx : Selection Z ω κ θ d T A D)
    (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (ih : M.mem i h) (il : M.IsLimitOrdinal i)
    (freq : ∀ z, M.mem z i → ∃ j, M.mem j i ∧ M.mem z j ∧ HitFrom_d (pairs Z) ω A D j h β) :
    HitFrom_d (pairs Z) ω A D i h β := by
  obtain ⟨z,zi⟩ := il.2.1
  obtain ⟨j,ji,_,_,n,_,_,_,x,_⟩ := freq z zi
  have di := il.1.transitive _ ji _ (ctx.raw n).1.1
  obtain ⟨U,L,B,W,E,s,p,l,u,_⟩ := x.2
  have src := (ctx.arc.good l.1).toBasis.cut l.2.2.2.1.1
  have sub := r.1.2.1.1.transitive _ ih
  have iu := sub_comp sub u.1.2.2.1.1
  have pu := u.1.2.2.1.2.1
  obtain ⟨X,g⟩ := src.hull iu pu pu
  have req : Approximates Z ω i X fun a Y =>
      HitFrom_d (pairs Z) ω A D a h β ∧ Crossing_d (pairs Z) ω A h β a Y := by
    intro b bi q fq qx
    obtain ⟨c,ci,V,k,qv⟩ := src.initial_capture il g fq qx
    obtain ⟨t,ti,bt,ct⟩ := higher Z il bi ci
    obtain ⟨a,ai,ta,hit⟩ := freq _ ti
    obtain ⟨δ,n',jh,al,Y,y,ty⟩ := hit
    have m := ((crossing_iff ctx.arc.hierarchy l u).mp y).2.1
    have inc := (il.1.mem ai).transitive _ ta
    exact ⟨Y,sub_comp qv (k.seed_mono m ((il.1.mem ai).transitive _ (inc _ ct))),
      m.seed_mono g (il.1.transitive _ ai),a,ai,inc _ bt,⟨δ,n',jh,al,Y,y,ty⟩,y⟩
  have tests := req.imply fun _ _ a => (crossing_iff ctx.arc.hierarchy l u).mp a.2
  have v := (crossing_iff ctx.arc.hierarchy l u (i := i) (X := X)).mpr
    ⟨Branches_d.at_limit ctx.arc il sub (tests.imply fun _ _ a => a.1),
      SpanComparison_d.at_limit src il iu pu (tests.imply fun _ _ a => a.2)⟩
  apply ctx.keep r ih di il v
  intro α ab ax sm t ti
  obtain ⟨_,_,a,ai,ta,m,hit,y⟩ := ((req.mark ctx.base.hw ax) _ ti).take ctx.base.hw
  exact ⟨a,ai,ta,y.lower_hit ctx r hit ab m sm⟩

end InfinitaryCombinatorics.Jensen.Morass
