import MorassTwoTrackCode

/-! # The recursion rule for an unfinished entrance

Up to the starting index j the stored codes are constant and only
the tower prefixes matter. From j on, each new record compares with
every active predecessor, including at limits of countable cofinality.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate Outstanding_d / morassTwoOutstanding_m (i X k E T b t) in M :=
  ⟪(∃ B, Cell_d(T,k,b,B)) ∧ TwoLevels_d(b) ∧ EntranceLabels_d(E,i,X) ∧
    Map_d(E,i,b,t) ∧ Within_d(X,t) ∧ ∃ x, Pending_d(X,t,x)⟫

set_predicate TrackPast_d / morassTwoTrackPast_m (P j i X h F V c v) in M :=
  ⟪∀ k ∈ h, ∀ E T b t, TrackAt_d(P,k,E,T,b,t) →
    Keeps_d(E,T,k,F,V) ∧ (Le_d(j,k) →
      (Formula.satisfies_isSuccessor_iff(h,k) → BottomMove_d(V,k,h)) ∧
        ∃ f, GrowingMap_d(F,i,X,b,c,t,v,f))⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate TrackRule_d / morassTwoTrackRule_m (κ D U j a i X s P h F V c v) in M using I :=
  ⟪TowerAt_d(κ,F,V,h) ∧
    (Le_d(h,j) → Same_d(F,D) ∧ Same_d(V,U) ∧ Same_d(c,a) ∧ Same_d(v,s)) ∧
    (Le_d(j,h) → Outstanding_d(i,X,h,F,V,c,v)) ∧ TrackPast_d(P,j,i,X,h,F,V,c,v)⟫

set_predicate NextTrack_d / morassTwoNextTrack_m (κ D U j a i X s P z) in M using I :=
  ⟪∃ h F V c v, Formula.satisfies_isDomain_iff(h,P) ∧ TrackCode_d(z,F,V,c,v) ∧
    TrackRule_d(κ,D,U,j,a,i,X,s,P,h,F,V,c,v)⟫

end

structure EntranceRun (Z : M.Models ZF) (κ D U j a i X s P H : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) P H
  state : ∀ k, M.mem k H → ∃ E T b t, TrackAt_d P k E T b t ∧
    TrackRule_d (pairs Z) κ D U j a i X s P k E T b t

namespace EntranceRun
variable (ctx : EntranceRun Z κ D U j a i X s P H)
include ctx

theoremₛ rule (kh : M.mem k H) (u : TrackAt_d P k E T b t) :
    TrackRule_d (pairs Z) κ D U j a i X s P k E T b t := by
  obtain ⟨_,_,_,_,v,w⟩ := ctx.state _ kh
  obtain ⟨rfl,rfl,rfl,rfl⟩ := u.eq v ctx.seq
  exact w

theoremₛ start (jh : M.mem j H) : TrackAt_d P j D U a s := by
  obtain ⟨_,_,_,_,v,w⟩ := ctx.state _ jh
  obtain ⟨rfl,rfl,rfl,rfl⟩ := w.2.1 (.inl rfl)
  exact v

theoremₛ previous (p : TrackAt_d P k E T b t) (q : TrackAt_d P l F V c v)
    (kl : Le_d k l) (lh : M.mem l H) : Keeps_d E T k F V := by
  rcases kl with rfl|kl
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p.eq q ctx.seq
    exact Keeps_d.ident _ _ _
  exact ((ctx.rule lh q).2.2.2 _ kl _ _ _ _ p).1

end EntranceRun

end InfinitaryCombinatorics.Jensen.MorassTwo
