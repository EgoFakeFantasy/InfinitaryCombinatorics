import MorassSuccessorRow

/-! # The initial diagram

Both the level index and its width are obtained from the model's ω.
The first registry is empty.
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

theoremₛ Base.start (base : Base Z ω κ) :
    ∃ e l D, (∀ x, ¬ M.mem x e) ∧ M.SuccessorOf l e ∧
      Stage Z D l ∧ Cell_d D e l e ∧ NarrowLevels_d D l κ ∧ Straighten_d D l := by
  obtain ⟨e,zero,ew⟩ := base.hw.1.1
  obtain ⟨l,s,lw⟩ := base.hw.1.2 e ew
  have eo := (base.ord.mem base.wk).mem ew
  have lo := (base.ord.mem base.wk).mem lw
  have init : Stage Z e e :=
    ⟨eo,⟨fun _ m => (zero _ m).elim,fun _ m => (zero _ m).elim⟩,fun _ m => (zero _ m).elim⟩
  have row : Row_d e e l e :=
    ⟨lo,⟨e,s.predecessor_mem⟩,fun _ => ⟨e,zero,s⟩,fun _ m => (zero _ m).elim,
      fun _ m => (zero _ m).elim,fun _ m => (zero _ m).elim,
      fun _ _ m => (zero _ m).elim,fun _ m => (zero _ m).elim⟩
  obtain ⟨D,app⟩ := append_row Z e e l e
  have eq {j} (jl : M.mem j l) : j = e :=
    (pred_cases Z s jl).elim id fun m => (zero _ m).elim
  refine ⟨e,l,D,zero,s,app.stage init row s,app.last,?_,?_⟩
  · intro j jl u A c
    obtain rfl := eq jl
    obtain ⟨rfl,_⟩ := (app.2 _ _).mp c
    exact base.ord.transitive _ base.wk _ lw
  intro j jl i x y edge
  exact (zero i (eq jl ▸ edge.lt)).elim

end InfinitaryCombinatorics.Jensen.Morass
