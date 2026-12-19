import MorassNetworkLaws

/-! # Limit coordinates and cofinal labels

A bounded nonempty part of the small-limit labels has a last
member when it contains its limit points. A nonzero limit rank
therefore has earlier labels cofinal in the raw ordinal.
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

theoremₛ Selection.dense (ctx : Selection Z ω κ θ d T A D)
    (b : RankAt_d D h β y) (lim : M.IsLimitOrdinal y) (zb : M.mem z β) :
    ∃ α, M.mem α β ∧ M.mem z α ∧ Rd_entry_d h α D := by
  obtainₛ Q, read := ⟪α ∈ β | rd_entry0_sat_l(h,α,D)⟫
  have o := (ctx.raw b.selected).sm.2.1
  obtain ⟨t,ty⟩ := lim.2.1
  obtain ⟨α,ab,p⟩ := b.earlier ty
  apply Classical.byContradiction
  intro no
  have bd : ∀ a, M.mem a Q → a = z ∨ M.mem a z := by
    intro a m
    obtain ⟨u,n⟩ := (read _).mp m
    rcases o.compare_eq_l Z.1 u zb with e|az|za
    · exact .inl e
    · exact .inr az
    exact (no ⟨a,u,za,n⟩).elim
  have sub : M.MemberSubset Q β := fun _ m => ((read _).mp m).1
  obtain ⟨a,m,last⟩ := closed_max Z o sub ⟨α,(read _).mpr ⟨ab,p.selected⟩⟩ zb bd (by
    intro d db dl freq
    obtain ⟨x,xd⟩ := dl.2.1
    obtain ⟨c,cd,_,cq⟩ := freq _ xd
    have hc := (ctx.raw ((read _).mp cq).2).sm.1
    refine (read _).mpr ⟨db,ctx.down b.selected db ⟨dl.1.transitive _ cd _ hc,dl.1,?_⟩⟩
    intro u ud
    obtain ⟨v,vd,uv,n⟩ := freq _ ud
    obtain ⟨w,wv,uw,l⟩ := (ctx.raw ((read _).mp n).2).sm.2.2 _ uv
    exact ⟨w,dl.1.transitive _ vd _ wv,uw,l⟩)
  obtain ⟨u,n⟩ := (read _).mp m
  obtain ⟨v,k⟩ := ctx.rank n
  obtain ⟨w,wy,vw⟩ := lim.2.2 _ ((k.lt Z b).mp u)
  obtain ⟨c,cb,g⟩ := b.earlier wy
  have ac := (k.lt Z g).mpr vw
  have le := last c ((read _).mpr ⟨cb,g.selected⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) a (or_sub (o.mem u) le _ ac)

theoremₛ Track_d.continuous (tr : Track_d (pairs Z) ω A D i δ x h β y X)
    (ctx : Selection Z ω κ θ d T A D) (lim : M.IsLimitOrdinal x)
    (read : ∀ t, M.mem t x → ∀ b, Rd_entry_d t b f ↔ TracePair_d D i h β X t b)
    (co : CofinalTrace_d β X) : ContinuousEnd_d f x y := by
  intro z zy
  obtain ⟨ν,nb,w⟩ := tr.target.earlier zy
  obtain ⟨η,eb,ex,ne⟩ := co _ nb
  obtain ⟨_,_,_,_,_,win⟩ := tr.chart ctx
  have c := win.chart
  obtain ⟨ξ,xd,l⟩ := win.tr.forward c.iso eb ex
  obtain ⟨γ,gd,xg,n⟩ := ctx.dense tr.source lim xd
  obtain ⟨α,ab,_,e⟩ := win.tr.back c.iso gd
  have na := (win.bo.mem ab).transitive _ ((c.mem l e).mpr xg) _ ne
  have sm := (win.label tr.crossing.1.1 ab e).mpr (ctx.raw n).sm
  obtain ⟨b,r⟩ := ctx.rank (ctx.down tr.target.selected ab sm)
  obtain ⟨t,s⟩ := ctx.rank n
  obtain ⟨p,tx,by'⟩ := tr.prior ctx win r s ab e
  exact ⟨t,tx,b,by',(read _ tx _).mpr p,(w.lt Z r).mp na⟩

end InfinitaryCombinatorics.Jensen.Morass
