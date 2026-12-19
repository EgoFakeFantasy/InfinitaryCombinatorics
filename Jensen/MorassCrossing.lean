import MorassBranchSlice

/-! # Canonical comparisons at limits of small layers

Both operations preserve all lower tests. Restriction takes an
initial segment of the target. Factorization takes a smaller seed
through a single fixed collapse.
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
set_predicate Crossing_d / crossingMorass_m (ω A κ β i X) in M using I :=
  ⟪Branches_d(ω,A,κ,β,X,i) ∧ ∃ U L B W E s p,
    FirstSpan_d(ω,A,κ,β,U,L,B,W,E,s) ∧ Standard_d(ω,U,L,B,s,κ,p) ∧
    SpanComparison_d(ω,κ,β,U,B,W,s,p,i,X)⟫

theoremₛ crossing_iff (H : Hierarchy Z ω A)
    (l : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p) :
    Crossing_d (pairs Z) ω A κ β i X ↔
      Branches_d (pairs Z) ω A κ β X i ∧ SpanComparison_d (pairs Z) ω κ β U B W s p i X := by
  constructor
  · rintro ⟨br,_,_,_,_,_,_,_,g,d,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := l.unique H g
    obtain rfl := std.unique (H.good l.1).well d
    exact ⟨br,h⟩
  exact fun h => ⟨h.1,_,_,_,_,_,_,_,l,std,h.2⟩

theoremₛ Crossing_d.mono (h : Crossing_d (pairs Z) ω A κ β i X)
    (H : Hierarchy Z ω A) (g : Crossing_d (pairs Z) ω A κ β a Y)
    (ai : M.MemberSubset a i) : M.MemberSubset Y X := by
  obtain ⟨_,_,_,_,_,_,_,l,d,t⟩ := h.2
  exact ((crossing_iff H l d).mp g).2.1.seed_mono t.1 ai

theoremₛ Crossing_d.unique (h : Crossing_d (pairs Z) ω A κ β i X)
    (H : Hierarchy Z ω A) (g : Crossing_d (pairs Z) ω A κ β i Y) : X = Y :=
  sub_eq Z (g.mono H h (sub_id _)) (h.mono H g (sub_id _))

theoremₛ Crossing_d.slice (h : Crossing_d (pairs Z) ω A κ β i X)
    (arc : Archive Z ω T A) (bo : M.IsOrdinal β)
    (ab : M.mem α β) (ax : M.mem α X) (sm : SmallLimit_d (pairs Z) ω κ α) :
    ∃ Y V N D R F t, FirstSpan_d (pairs Z) ω A κ α V N D R F t ∧
      M.mem V X ∧ Slice_d X V Y ∧ Crossing_d (pairs Z) ω A κ α i Y := by
  obtain ⟨V,N,D,R,F,t,p,Y,l,d,vx,cut,cmp⟩ := h.1.2.2 _ ab ax sm
  exact ⟨Y,_,_,_,_,_,_,l,vx,cut,h.1.slice arc l.1 bo l.2.1 ab ax sm cut,
    _,_,_,_,_,_,_,l,d,cmp⟩

theoremₛ Crossing_d.project (h : Crossing_d (pairs Z) ω A κ β i X)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β)
    (wk : M.mem ω κ) (ik : M.mem i κ) (il : M.IsLimitOrdinal i) :
    ∃ U L P S j δ, SpanChart Z ω T A κ β U L X P S j i δ ∧
      SmallLimit_d (pairs Z) ω i δ ∧
      (∃ D R F t, FirstSpan_d (pairs Z) ω A i δ P S D R F t) ∧
      ∀ a, M.MemberSubset a i → ∀ Y Q, Copies_d j Y Q →
        (Crossing_d (pairs Z) ω A κ β a Y ↔ Crossing_d (pairs Z) ω A i δ a Q) := by
  obtain ⟨U,L,B,W,E,s,p,l,std,big⟩ := h.2
  have H := arc.hierarchy
  obtain ⟨P,S,D,R,F,t,m,j,δ,g,d,tr,_,od,cc,r⟩ :=
    big.condense H l std sm.2.1 sm.1 ik il
  have win := window_of_span arc l g r cc big.2.1 sm.2.1 wk sm.1 tr
  obtain ⟨_,layer⟩ := win.layer
  have s' := h.1.1.1.project arc.hw layer win.floor win.chart wk sm.1 win.ki od tr
  refine ⟨_,_,_,_,_,_,win,s',⟨_,_,_,_,g⟩,?_⟩
  intro a ai Y Q cp
  exact (crossing_iff H l std).trans ((and_congr (h.1.factor win ik il ai cp)
    (big.factor cc std.1.2.2.1.1 tr ai cp)).trans (crossing_iff H g d).symm)

end InfinitaryCombinatorics.Jensen.Morass
