import MorassTwoMarkIndex

/-! # One stage, level and point for a large family of paths

Regularity of the second successor is used on the set of paths.
This is separate from pressing down on the levels of each path.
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


theoremₛ large_fibre {n : Nat} {holds : M.Domain → M.Domain → Prop}
    (b : Base Z ω θ) (hu : M.IsHartogsNumber (pairs Z) μ θ)
    (bound : M.CardinalLessOrEqual (pairs Z) P θ) (large : ¬ M.CardinalLessOrEqual (pairs Z) Q θ)
    (φ : BinarySchema n) (ρ : Env M n) (read : ∀ k p, φ.denote ρ k p ↔ holds k p)
    (each : ∀ p, M.mem p Q → ∃ k, M.mem k P ∧ holds k p) :
    ∃ k, M.mem k P ∧ ∃ B, ¬ M.CardinalLessOrEqual (pairs Z) B θ ∧
      ∀ p, M.mem p B → M.mem p Q ∧ holds k p := by
  obtain ⟨tm,c⟩ := b.next hu
  apply Classical.byContradiction
  intro no
  have small : Few_d (pairs Z) μ Q := by
    apply c.cover φ ρ ⟨θ,tm,bound⟩
    · intro k l B cut
      refine ⟨θ,tm,Classical.byContradiction fun big => no ⟨k,l,B,big,?_⟩⟩
      exact fun p h => ((cut p).mp h).imp id (read _ _).mp
    intro p pq
    obtain ⟨k,l,v⟩ := each p pq
    exact ⟨k,l,(read _ _).mpr v⟩
  obtain ⟨_,m,v⟩ := small
  exact large (smaller Z v ((hu.2 _ (c.ord.mem m)).mp m))

theoremₛ large_key_fibre (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (large : ¬ M.CardinalLessOrEqual (pairs Z) Q θ)
    (each : ∀ p, M.mem p Q → ∃ k, M.mem k κ ∧ StationaryKey_d D V κ R J θ S k p) :
    ∃ k, M.mem k κ ∧ ∃ B, ¬ M.CardinalLessOrEqual (pairs Z) B θ ∧
      ∀ p, M.mem p B → M.mem p Q ∧ StationaryKey_d D V κ R J θ S k p := by
  obtain ⟨kt,b⟩ := base.next ht
  let ρ : Env M 7 := (⟨fun _ => D,fun _ => D⟩ : Env M 1) |>.push V |>.push κ
    |>.push R |>.push J |>.push θ |>.push S
  let φ : BinarySchema 7 :=
    {code := closedₛ morassTwoStationaryKey_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read k p : φ.denote ρ k p ↔ StationaryKey_d D V κ R J θ S k p :=
    readₛ morassTwoStationaryKey_sat_l Z.1 ..
  exact large_fibre b hu (ZF.exists_inclusionInjection Z (pairs Z) (ht.1.transitive _ kt))
    large φ ρ read each

theoremₛ large_nonempty (Z : M.Models ZF) (big : ¬ M.CardinalLessOrEqual (pairs Z) B θ) :
    ∃ p, M.mem p B := by
  apply Classical.byContradiction
  intro no
  exact big (ZF.exists_inclusionInjection Z (pairs Z) (fun p m => (no ⟨p,m⟩).elim))

set_predicate SupportsMark_d / morassTwoSupportsMark_m (D V κ R θ S i a u p X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ θ ∧ x ∈ S ∧ ReadsMark_d(D,V,κ,R,i,a,u,p,x)⟫

namespace MarkIndex
variable (index : MarkIndex Z κ J)
include index

theoremₛ support (key : MarkKey_d J k i a u) (v : StationaryKey_d D V κ R J θ S k p)
    (d : SupportsMark_d D V κ R θ S i a u p X) : M.MemberSubset X S ∧ Oc_stationary_d θ X := by
  refine ⟨fun _ m => ((d _).mp m).2.1,fun _ m => ((d _).mp m).1,?_⟩
  intro C club
  obtain ⟨x,xc,xs,_,_,_,r,t⟩ := v _ club
  obtain ⟨rfl,rfl,rfl⟩ := index.one key r
  exact ⟨x,(d _).mpr ⟨club.1.1 _ xc,xs,t⟩,xc⟩

end MarkIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
