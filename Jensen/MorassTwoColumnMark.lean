import MorassTwoTrackLabels
import MorassTwoColumnMaps

/-! # Reading the limit mark from ranks of labelled columns

Use the common label order to define an internal increasing graph on
the terminal row. Two occurrences of a label have equal rank, even
when neither of their stages was specified in advance.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate MarksOnto_d / morassTwoMarksOnto_m (P A δ) in M :=
  ⟪∀ z ∈ δ, ∃ i x σ f b d, MarkSite_d(P,A,i,x,σ,f,b) ∧ rd_entry0_sat_l(d,z,b)⟫

set_predicate TaggedRank_d / morassTwoTaggedRank_m (J G T l y) in M :=
  ⟪∃ r, ColumnTag_d(J,G,r,l) ∧ rd_entry0_sat_l(r,y,T)⟫

namespace ColumnLabels_d
variable (labels : ColumnLabels_d D U H p J δ G) (line : Along Z D N U V H p)
  (rank : ColumnRank_d D U p T w)
include labels line rank

theoremₛ rank_order (a : TaggedRank_d J G T l x) (b : TaggedRank_d J G T k y) :
    M.mem l k ↔ M.mem x y := by
  obtain ⟨_,s,r⟩ := a
  obtain ⟨_,t,q⟩ := b
  exact (labels.order line (rank.col r) (rank.col q) s t).trans (rank.lt r q)

theoremₛ rank_eq (a : TaggedRank_d J G T l x) (b : TaggedRank_d J G T l y) :
    x = y := by
  obtain ⟨_,_,r⟩ := id a
  obtain ⟨_,_,q⟩ := id b
  rcases rank.1.compare_eq_l Z.1 (rank.mem r) (rank.mem q) with e|xy|yx
  · exact e
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((labels.rank_order line rank a b).mpr xy)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((labels.rank_order line rank b a).mpr yx)).elim

theoremₛ make_mark (hit : ∀ l, M.mem l δ → ∃ i, M.mem i J ∧ ∃ u, Cell_d G i l u) :
    ∃ h, Arrow_d δ w h ∧ ∀ l y, Rd_entry_d l y h ↔ TaggedRank_d J G T l y := by
  let I := pairs Z
  obtainₛ h, fn, read := ⟪l ∈ δ ↦ y ∈ w | TaggedRank_d(J,G,T,l,y)⟫ using I
  case total =>
    intro l ld
    obtain ⟨i,a,u,c⟩ := hit _ ld
    obtain ⟨_,r,v,t⟩ := rank.map line (labels.2.2.2.1 _ a _ _ c).2
    exact ⟨_,r,⟨i,a,u,v,c⟩,t⟩
  case unique => exact fun _ _ _ _ => labels.rank_eq line rank
  case bound =>
    rintro _ _ _ ⟨_,_,t⟩
    exact rank.mem t
  have graph l y : Rd_entry_d l y h ↔ TaggedRank_d J G T l y := by
    refine (read _ _).trans ⟨And.right,fun s => ⟨?_,s⟩⟩
    obtain ⟨_,t,_⟩ := s
    exact labels.bound t
  exact ⟨h,⟨fn0_of_function_l (ZF.modelsKP Z) fn,fun _ _ _ _ a b =>
    labels.rank_order line rank ((graph _ _).mp a) ((graph _ _).mp b)⟩,graph⟩

end ColumnLabels_d

theoremₛ VerticalMarks_d.covers (marks : VerticalMarks_d D U J P A δ)
    (arr : Arrow_d J N P) (codes₀ : VerticalCodes_d P A G) (hit : MarksOnto_d P A δ)
    (ld : M.mem l δ) : ∃ i, M.mem i J ∧ ∃ u, Cell_d G i l u := by
  obtain ⟨_,_,_,_,_,_,s,dl⟩ := hit _ ld
  obtain ⟨_,⟨_,_,_,af⟩,ab⟩ := marks.data s
  obtain ⟨_,du⟩ := af.get (ab.fn.bound_l dl).1
  exact ⟨_,(arr.fn.bound_l s.1).1,_,(codes₀ _ _ _ _ _ s _ _).mpr ⟨_,dl,du⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
