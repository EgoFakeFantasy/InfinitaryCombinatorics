import MorassTwoMarkBranch

/-! # Injecting incompatible branches into the path set

Different supports may code the same path. A missing horizontal
edge distinguishes the paths, without requiring a common index
of the supports or a choice of representatives outside the model.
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


set_predicate MarkFamily_d / morassTwoMarkFamily_m (D U V H θ i a u P) in M :=
  ⟪(∀ X ∈ P, MarkBranch_d(D,U,V,H,θ,i,a,u,X)) ∧
    ∀ X ∈ P, ∀ Y ∈ P, Same_d(X,Y) ∨ MarkCross_d(D,U,V,H,i,a,u,X,Y)⟫

set_predicate OnStationary_d / morassTwoOnStationary_m (θ S P) in M :=
  ⟪∀ X ∈ P, X ⊆ S ∧ Oc_stationary_d(θ,X)⟫

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ mark_injection (family : MarkFamily_d D U V H θ i a u P) :
    ∃ Q, (∀ p, M.mem p Q ↔ Path_d E θ p) ∧ M.CardinalLessOrEqual (pairs Z) P Q := by
  let I := pairs Z
  obtain ⟨Q,all⟩ := path_set Z E θ
  obtainₛ F, fn, read := ⟪X ∈ P ↦ p ∈ Q |
    Path_d(E,θ,p) ∧ MarkThread_d(R,i,u,X,p)⟫ using I
  case total =>
    intro X xp
    obtain ⟨p,h,m⟩ := ctx.marked_path (family.1 _ xp)
    exact ⟨p,h,m⟩
  case unique =>
    intro X xp p q h d
    exact ctx.mark_unique (family.1 _ xp) h.1 d.1 h.2 d.2
  refine ⟨Q,all,F,fn,?_⟩
  intro X Y p m n
  obtain ⟨xp,h,l⟩ := (read _ _).mp m
  obtain ⟨yp,_,r⟩ := (read _ _).mp n
  rcases family.2 _ xp _ yp with eq|t
  · exact eq
  exact ((ctx.mark_cross (family.1 _ xp) (family.1 _ yp) h h l r).mp t rfl).elim

theoremₛ many (family : MarkFamily_d D U V H θ i a u P)
    (large : ¬ M.CardinalLessOrEqual (pairs Z) P θ) :
    ∃ Q, (∀ p, M.mem p Q → Path_d E θ p) ∧ ¬ M.CardinalLessOrEqual (pairs Z) Q θ := by
  obtain ⟨Q,h,l⟩ := ctx.mark_injection family
  exact ⟨Q,fun _ m => (h _).mp m,fun v => large (smaller Z l v)⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
