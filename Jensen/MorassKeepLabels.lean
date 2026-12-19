import MorassVisitClub

/-! # Transferring visits through a chart

At an intermediate seed it suffices to test visits to the labels
of the original row that the hull sees. This also applies to a
limit of seeds in a lower row.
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

theoremₛ Crossing_d.at_label (x : Crossing_d (pairs Z) ω A h β i X)
    (win : SpanChart Z ω T A h β U L X P S j i δ) (ih : M.mem i h)
    (il : M.IsLimitOrdinal i) (od : M.IsOrdinal δ)
    (ab : M.mem α β) (e : Rd_entry_d α γ j)
    (sm : SmallLimit_d (pairs Z) ω h α) :
    Descends_d (pairs Z) ω A i γ h α := by
  have c := win.chart
  obtain ⟨Y,y,s⟩ := x.restrict_trace win.arc win.bo ab (c.src e) sm
  have ty := (member_trace c.iso c.vt e).to_type Z c.iso
    (od.mem ((win.tr.2 _ _ e).mp ab))
  exact ⟨ih,il,Y,y,ty.change fun z => ⟨fun m => ⟨(s z m.2).mp m.1,m.2⟩,
    fun m => ⟨(s z m.2).mpr m.1,m.2⟩⟩⟩

namespace Selection
variable (ctx : Selection Z ω κ θ d T A D)
include ctx

theoremₛ keep (r : RawLabel_d (pairs Z) ω κ θ d h β)
    (ih : M.mem i h) (di : M.mem d i) (il : M.IsLimitOrdinal i)
    (x : Crossing_d (pairs Z) ω A h β i X)
    (old : ∀ α, M.mem α β → M.mem α X → SmallLimit_d (pairs Z) ω h α →
      ∀ z, M.mem z i → ∃ a, M.mem a i ∧ M.mem z a ∧ HitFrom_d (pairs Z) ω A D a h α) :
    HitFrom_d (pairs Z) ω A D i h β := by
  obtain ⟨_,_,_,_,_,δ,win,s,_⟩ := x.project ctx.arc r.sm (ctx.wh r) ih il
  have c := win.chart
  refine ⟨δ,(ctx.read _ _).mpr ⟨ctx.project r x di il ih win s,?_⟩,
    ih,il,X,x,win.tr.to_type Z c.iso s.2.1⟩
  intro γ gd sg z zi
  obtain ⟨α,ab,ax,e⟩ := win.tr.back c.iso gd
  have sm := (win.label x.1.1 ab e).mpr sg
  have v := x.at_label win ih il s.2.1 ab e sm
  obtain ⟨a,ai,za,ξ,n,g⟩ := old α ab ax sm z zi
  exact ⟨a,ai,za,ξ,n,(v.factor ctx.arc sm (ctx.wh r) ai).mp g⟩

theoremₛ top_step (bt : M.mem β θ) (sm : SmallLimit_d (pairs Z) ω κ β)
    (old : ∀ α, M.mem α β → SmallLimit_d (pairs Z) ω κ α →
      Often_d (pairs Z) ω A D κ α) : Often_d (pairs Z) ω A D κ β := by
  obtain ⟨_,_,_,_,_,_,_,top⟩ := ctx.top bt sm
  obtain ⟨C,c,vis⟩ := top.visit_club old
  intro z zk
  obtain ⟨l,lk,zl,dl⟩ := higher Z ctx.base.lim zk ctx.dk
  obtain ⟨i,ik,ic,li⟩ := (Square.club_iff.mpr c).2.1 _ lk
  have sub := (ctx.base.ord.mem ik).transitive _ li
  obtain ⟨_,il,X,x,earlier⟩ := vis i ic
  exact ⟨i,ik,sub _ zl,ctx.keep (raw_top ctx.base ctx.dk bt sm) ik (sub _ dl) il x earlier⟩

theoremₛ top_often (bt : M.mem β θ) (sm : SmallLimit_d (pairs Z) ω κ β) :
    Often_d (pairs Z) ω A D κ β := by
  let I := pairs Z
  obtainₛ Q, read := ⟪b ∈ θ | SmallLimit_d(ω,κ,b) ∧ ¬ Often_d(ω,A,D,κ,b)⟫ using I
  apply Classical.byContradiction
  intro n
  obtain ⟨b,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨β,(read _).mpr ⟨bt,sm,n⟩⟩
  obtain ⟨t,s,bad⟩ := (read _).mp m
  apply bad
  exact ctx.top_step t s fun α ab u => Classical.byContradiction fun fail =>
    min _ ((read _).mpr ⟨ctx.ht.1.transitive _ t _ ab,u,fail⟩) ab

theoremₛ top_selected (bt : M.mem β θ) (sm : SmallLimit_d (pairs Z) ω κ β) :
    Rd_entry_d κ β D :=
  (ctx.read _ _).mpr ⟨raw_top ctx.base ctx.dk bt sm,
    fun _ ab => ctx.top_often (ctx.ht.1.transitive _ bt _ ab)⟩

end Selection

end InfinitaryCombinatorics.Jensen.Morass
