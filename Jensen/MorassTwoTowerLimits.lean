import MorassTwoTowerHeights

/-! # Both diagrams at a limit of towers

At a proper limit the lower height stays below κ. Close both
tables with the continuous limit theorem. At the end of the whole
recursion the lower and upper tables both have length κ. No top
at κ is asserted.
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


variable (I : kpair_convention_l.Interpretation M) in
set_predicate ProperTables_d / morassTwoProperTables_m (κ E T) in M using I :=
  ⟪Diagram_d(E,κ) ∧ NarrowLevels_d(E,κ,κ) ∧ Stages_d(E,T,κ) ∧ Spans_d(E,T,κ) ∧
    CofinalRows_d(T,κ,κ) ∧ ∀ j ∈ κ, Light_d(κ,T,j)⟫

namespace TowerUnion
variable (ctx : TowerUnion Z κ R H E T)
include ctx

theoremₛ lower_view (ok : M.IsOrdinal κ) (c : CofinalRows_d T H θ) (xt : M.mem x θ) :
    ∃ D N, M.mem x N ∧ Stage Z D N ∧ NarrowLevels_d D N κ ∧ Copies_d N D E := by
  obtain ⟨j,jh,a,A,cj,xa⟩ := c.2 _ xt
  obtain ⟨D,U,N,L,b,t,_,q⟩ := ctx.view jh
  have cp := (q.copies t).1
  obtain ⟨bk,nb,d,n,_,lj,old,⟨_,v⟩,_⟩ := t
  obtain ⟨rfl,_⟩ := old.1.eq lj.predecessor_mem ((q.1 _ (.inl rfl) _ _).mp cj) v
  exact ⟨D,N,(Le_d.pred Z nb).mpr (.inr xa),⟨KP.successor_isOrdinal (ZF.modelsKP Z)
    (ok.mem bk) nb,d⟩,n,cp⟩

theoremₛ lower (ok : M.IsOrdinal κ) (c : CofinalRows_d T H θ) :
    Diagram_d E θ ∧ NarrowLevels_d E θ κ := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i it
    obtain ⟨_,_,u,st,_,q⟩ := ctx.lower_view ok c it
    obtain ⟨_,_,cell⟩ := st.cell u
    exact ⟨_,_,(q _ u _ _).mpr cell⟩
  · intro i it _ _ _ _ x y
    obtain ⟨_,_,u,st,_,q⟩ := ctx.lower_view ok c it
    exact st.diag.1.eq u ((q _ u _ _).mp x) ((q _ u _ _).mp y)
  · intro i it _ _ x
    obtain ⟨_,_,u,st,_,q⟩ := ctx.lower_view ok c it
    exact (st.row u ((q _ u _ _).mp x)).change (fun _ l => q _ (st.down u l))
  intro i it _ _ x
  obtain ⟨_,_,u,_,n,q⟩ := ctx.lower_view ok c it
  exact n _ u _ _ ((q _ u _ _).mp x)

theoremₛ proper_limit (base : Base Z ω κ) (hk : M.mem H κ) :
    ∃ θ, OpenTower_d (pairs Z) κ E θ T H := by
  obtain ⟨θ,lim,_,c⟩ := ctx.heights base.ord
  have tk := c.small base ctx.table hk lim.1 (fun _ m _ _ d => ctx.endpoint m d)
  obtain ⟨d,n⟩ := ctx.lower base.ord c
  exact ⟨θ,hk,ctx.lim,tk,lim,d,n,ctx.stages base.ord,ctx.spans base.ord,c,
    fun _ m => ctx.light m⟩

theoremₛ complete (ok : M.IsOrdinal κ) (same : H = κ) :
    ProperTables_d (pairs Z) κ E T := by
  subst H
  have c := ctx.full_height ok rfl
  obtain ⟨d,n⟩ := ctx.lower ok c
  exact ⟨d,n,ctx.stages ok,ctx.spans ok,c,fun _ m => ctx.light m⟩

theoremₛ keep_after (cof : CofinalRows_d T H θ)
    (ot : M.IsOrdinal θ) (ends : DirectLower_d E θ D) (add : Append_d T H U θ F) :
    KeepsPast_d R H D U := by
  have cp := (ends.copy Z ot).same
  intro j jh V W p
  have q := ctx.past _ jh _ _ p
  refine ⟨fun _ l _ _ => (add.1 _ (l.inside ctx.lim.1 jh) _ _).trans (q.1 _ l _ _),?_⟩
  intro a A c
  have at' := cof.1 _ jh _ _ ((q.1 _ (.inl rfl) _ _).mpr c)
  exact fun _ l _ _ => (cp _ (l.inside ot at') _ _).trans (q.2 _ _ c _ l _ _)

end TowerUnion

theoremₛ TowerChain.complete (s : TowerChain Z κ R κ) (base : Base Z ω κ) :
    ∃ E T, ProperTables_d (pairs Z) κ E T ∧ KeepsPast_d R κ E T := by
  obtain ⟨E,T,past⟩ := s.gather
  have u : TowerUnion Z κ R κ E T := ⟨s,past,base.lim⟩
  exact ⟨E,T,u.complete base.ord rfl,past⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
