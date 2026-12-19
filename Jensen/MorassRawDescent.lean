import MorassTraceType

/-! # Raw comparisons and factorization

A seed and an endpoint determine the source label. An earlier
comparison to the endpoint factors through the intermediate label
in both directions. No choice of collapse maps enters the relation.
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
set_predicate Descends_d / descendsMorass_m (ω A i δ h β) in M using I :=
  ⟪i ∈ h ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
    ∃ X, Crossing_d(ω,A,h,β,i,X) ∧ TraceType_d(β,X,δ)⟫

theoremₛ Descends_d.unique (u : Descends_d (pairs Z) ω A i δ h β)
    (arc : Archive Z ω T A) (v : Descends_d (pairs Z) ω A i γ h β) : δ = γ := by
  obtain ⟨X,x,l⟩ := u.2.2
  obtain ⟨Y,y,k⟩ := v.2.2
  obtain rfl := x.unique arc.hierarchy y
  exact l.unique Z k

theoremₛ Crossing_d.restrict_trace (x : Crossing_d (pairs Z) ω A h β i X)
    (arc : Archive Z ω T A) (bo : M.IsOrdinal β) (ab : M.mem α β)
    (ax : M.mem α X) (sm : SmallLimit_d (pairs Z) ω h α) :
    ∃ Y, Crossing_d (pairs Z) ω A h α i Y ∧
      ∀ z, M.mem z α → (M.mem z X ↔ M.mem z Y) := by
  obtain ⟨Y,_,_,_,_,_,_,l,_,s,y⟩ := x.slice arc bo ab ax sm
  exact ⟨Y,y,fun z za => ⟨fun zn => (s z).mpr ⟨zn,l.2.1 z za⟩,s.left z⟩⟩

theoremₛ Crossing_d.descend (x : Crossing_d (pairs Z) ω A h β i X)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω h β) (wh : M.mem ω h)
    (ih : M.mem i h) (il : M.IsLimitOrdinal i) :
    ∃ δ, Descends_d (pairs Z) ω A i δ h β := by
  obtain ⟨_,_,_,_,_,δ,win,s,_⟩ := x.project arc sm wh ih il
  exact ⟨δ,ih,il,X,x,win.tr.to_type Z win.chart.iso s.2.1⟩

theoremₛ LabelSpace.lands (data : LabelSpace Z ω κ θ d T A)
    (r : RawLabel_d (pairs Z) ω κ θ d h β) (di : M.mem d i)
    (visit : Descends_d (pairs Z) ω A i δ h β) :
    RawLabel_d (pairs Z) ω κ θ d i δ := by
  obtain ⟨ih,il,X,x,l⟩ := visit
  obtain ⟨_,_,_,_,_,_,win,s,_⟩ := x.project data.arc r.sm (data.wh r) ih il
  obtain rfl := l.unique Z (win.tr.to_type Z win.chart.iso s.2.1)
  exact data.project r x di il ih win s

theoremₛ Descends_d.factor (visit : Descends_d (pairs Z) ω A i δ h β)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω h β)
    (wh : M.mem ω h) (ai : M.mem a i) :
    Descends_d (pairs Z) ω A a ξ h β ↔ Descends_d (pairs Z) ω A a ξ i δ := by
  obtain ⟨ih,il,X,x,l⟩ := visit
  obtain ⟨_,_,_,_,_,_,win,s,⟨_,_,_,_,p⟩,relay⟩ := x.project arc sm wh ih il
  have c := win.chart
  obtain rfl := l.unique Z (win.tr.to_type Z c.iso s.2.1)
  have sub := il.1.transitive _ ai
  constructor
  · rintro ⟨_,al,Y,g,b⟩
    obtain ⟨Q,cp⟩ := copy_ex Z c.iso (x.mono arc.hierarchy g sub)
    obtain ⟨_,u⟩ := trace_type Z s.2.1 Q
    obtain rfl := b.unique Z (u.pull Z c.iso win.tr cp)
    exact ⟨ai,al,Q,(relay a sub _ _ cp).mp g,u⟩
  rintro ⟨_,al,Q,g,b⟩
  obtain ⟨_,_,_,_,_,_,_,v,_,q⟩ := g.2
  obtain ⟨rfl,_⟩ := v.unique arc.hierarchy p
  obtain ⟨Y,cp⟩ := copy_back Z c.iso q.1.1
  exact ⟨win.seg _ ai,al,Y,(relay a sub _ _ cp).mpr g,b.pull Z c.iso win.tr cp⟩

end InfinitaryCombinatorics.Jensen.Morass
