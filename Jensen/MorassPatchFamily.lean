import MorassPatchOrder

/-! # From partial charts to separated prescriptions

The map from labels to traces is an internal injection. Its range
supplies the family needed for the terminal extension theorem.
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

theoremₛ Patches_d.separated (patches : Patches_d D h R S) (ctx : Stage Z D h) :
    ∃ U, Separated_d D h U ∧ M.CardinalLessOrEqual (pairs Z) S U := by
  let I := pairs Z
  obtain ⟨U,total,read⟩ := patches.traces ctx
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · intro A m
    obtain ⟨_,t,a⟩ := read A m
    exact patches.prescription ctx t a
  · intro A m B n
    obtain ⟨_,t,a⟩ := read A m
    obtain ⟨_,u,b⟩ := read B n
    rcases patches.compare_labels ctx t u a b with rfl|l
    · exact .inl (a.eq b Z)
    exact .inr l
  obtainₛ F, fn, val := ⟪t ∈ S ↦ A ∈ U | LabelTrace_d(R,t,A)⟫ using I
  case unique =>
    intro t _ A B a b
    exact a.eq b Z
  case bound =>
    intro t A mt a
    obtain ⟨_,m,b⟩ := total t mt
    exact b.eq a Z ▸ m
  refine ⟨F,fn,?_⟩
  intro t u A m n
  obtain ⟨mt,a⟩ := (val _ _).mp m
  obtain ⟨mu,b⟩ := (val _ _).mp n
  have irr : ¬ Apart_d D h A A := by
    have d := patches.prescription ctx mt a
    obtain ⟨p,hp,c⟩ := (d.guide ctx).path
    intro e
    exact hp.ne (e.compare ctx hp hp c c) Z rfl
  exact (patches.compare_labels ctx mt mu a b).resolve_right (fun l => l.elim irr irr)

theoremₛ Patches_d.complete (patches : Patches_d D κ R S)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) S κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  obtain ⟨_,s,b⟩ := patches.separated ⟨base.ord,d⟩
  exact s.complete base ht d width (fun l => big (smaller Z b l))

end InfinitaryCombinatorics.Jensen.Morass
