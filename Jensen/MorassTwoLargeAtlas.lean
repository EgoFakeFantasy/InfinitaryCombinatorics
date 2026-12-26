import MorassTwoAtlasWidths
import MorassTwoCopyAtlas
import MorassTwoAncestorChain
import MorassTwoCommonPaths

/-! # A criterion with neither terminal row prescribed

The same table D is used for the old rows, all point and arrow
images and a chain of paths at height θ. There is no given cell at
θ or at the last upper level κ. The criterion does not bound the
number of codes for proper pieces.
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
set_predicate LargeAtlas_d / morassTwoLargeAtlas_m (κ θ D U V Q) in M using I :=
  ⟪Diagram_d(D,κ) ∧ Low_d(κ,D) ∧ GraphRows_d(D,θ) ∧ Proper_d(D,U,V,κ,θ) ∧
    (∀ p ∈ Q, Path_d(D,θ,p)) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(Q,θ)⟫

namespace LargeAtlas_d
variable (big : LargeAtlas_d (pairs Z) κ θ D U V Q)
include big

theoremₛ source (ok : M.IsOrdinal κ) (ot : M.IsOrdinal θ) :
    SourceAtlas Z D κ U κ V θ :=
  ⟨⟨ok,big.1⟩,ok,ot,big.2.2.2.1.2.1,big.2.2.2.1.1⟩

theoremₛ build (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    Diagram_d D θ ∧ NarrowLevels_d D θ θ := by
  obtain ⟨kt,t⟩ := base.next ht
  have ctx := big.source base.ord t.ord
  have n : NarrowLevels_d D κ θ :=
    fun _ ik _ _ c => t.ord.transitive _ kt _ (big.2.1 _ ik _ _ c)
  exact ⟨ctx.diagram big.2.2.1,ctx.widths t kt n big.2.2.1⟩

theoremₛ chain (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    Chain_d D θ Q :=
  automatic_chain (base.next ht).2 (big.build base ht).1 big.2.2.2.2.1 big.2.2.2.2.2

theoremₛ append_lower (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) :
    ∃ E A, Append_d D θ E μ A ∧ Simplified_d (pairs Z) θ μ E ∧
      Low_d κ E ∧ Proper_d (pairs Z) E U V κ θ := by
  obtain ⟨kt,t⟩ := base.next ht
  obtain ⟨d,n⟩ := big.build base ht
  obtain ⟨p,_,b⟩ := big.2.2.2
  obtain ⟨E,A,e,u⟩ := (automatic_chain t d big.2.2.2.2.1 b).append_top t hu d n b
  have cp : LowerCopy Z D E θ := ⟨ht.1,e.1⟩
  exact ⟨E,A,e,u,fun _ ik _ _ c =>
    big.2.1 _ ik _ _ ((e.1 _ (ht.1.transitive _ kt _ ik) _ _).mp c),
    cp.proper base.ord kt p⟩

end LargeAtlas_d

theoremₛ System_d.large_atlas (s : System_d (pairs Z) κ θ μ D U)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) :
    ∃ V Q, LargeAtlas_d (pairs Z) κ θ D U V Q := by
  obtain ⟨kt,t⟩ := base.next ht
  obtain ⟨V,p⟩ := s.2.2.proper base.lim
  obtain ⟨Q,c,b⟩ := large_chain t hu s.1
  obtain ⟨H,h,d⟩ := s.1.1
  have ot := KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 h
  have down := ot.transitive _ h.predecessor_mem
  have lo : Diagram_d D θ :=
    ⟨⟨fun _ m => d.1.1 _ (down _ m),fun _ m => d.1.2 _ (down _ m)⟩,
      fun _ m => d.2 _ (down _ m)⟩
  have sub := ht.1.transitive _ kt
  exact ⟨V,Q,⟨⟨fun _ m => lo.1.1 _ (sub _ m),fun _ m => lo.1.2 _ (sub _ m)⟩,
    fun _ m => lo.2 _ (sub _ m)⟩,s.2.1,graph_rows lo,p,c.2.1,b⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
