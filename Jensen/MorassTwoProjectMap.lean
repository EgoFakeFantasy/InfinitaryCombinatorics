import MorassTwoStages
import MorassPaths

/-! # The strict level graph of an upper embedding

The endpoint belongs to the action on the lower diagram but not to
the ordinal which is its source in the projected ordinary morass.
We take the restriction inside the model. The resulting graphs
compose literally, even when distinct codes have the same action.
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


set_predicate LevelMap_d / morassTwoLevelMap_m (a b m f) in M :=
  ⟪Arrow_d(a,b,f) ∧ ∀ x y, rd_entry0_sat_l(x,y,f) → Level_d(m,x,y)⟫

theoremₛ Embedding_d.level_map (em : Embedding_d D a b m) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) : ∃ f, LevelMap_d a b m f := by
  let I := pairs Z
  obtainₛ (point) f, fn, read := ⟪x ∈ a ↦ y ∈ b | Level_d(m,x,y)⟫ using I
  case value =>
    intro x xa
    obtain ⟨y,_,p,_⟩ := em.fn.level (.inr xa)
    exact ⟨y,em.lt xa p,p,fun _ => em.level_eq (.inr xa) p⟩
  refine ⟨f,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,
    fun _ _ e => ((read _ _).mp e).2⟩
  intro x y u v xu yv
  obtain ⟨xa,hx⟩ := (read _ _).mp xu
  obtain ⟨ya,hy⟩ := (read _ _).mp yv
  refine ⟨fun xy => em.2.1.2.1 _ _ _ _ xy (.inr ya) hx hy,?_⟩
  intro uv
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) u
  rcases oa.compare_eq_l Z.1 xa ya with rfl|xy|yx
  · exact (ir ((em.level_eq (.inr ya) hx hy).symm ▸ uv)).elim
  · exact xy
  exact (ir ((ob.mem (em.lt xa hx)).transitive _ (em.2.1.2.1 _ _ _ _ yx (.inr xa) hy hx) _ uv)).elim

namespace LevelMap_d

theoremₛ arrow (h : LevelMap_d a b m f) : Arrow_d a b f := h.1

theoremₛ level (h : LevelMap_d a b m f) (r : Rd_entry_d x y f) :
    Level_d m x y := h.2 _ _ r

theoremₛ entry (h : LevelMap_d a b m f) (em : Embedding_d D a b m)
    (xa : M.mem x a) (l : Level_d m x y) : Rd_entry_d x y f := by
  obtain ⟨z,r⟩ := h.arrow.get xa
  exact em.level_eq (.inr xa) (h.level r) l ▸ r

theoremₛ unique (h : LevelMap_d a b m f) (Z : M.Models ZF) (em : Embedding_d D a b m)
    (r : LevelMap_d a b m g) : f = g :=
  graph_eq Z h.arrow.fn r.arrow.fn fun _ _ _ p q =>
    em.level_eq (.inr (h.arrow.fn.bound_l p).1) (h.level p) (r.level q)

theoremₛ product (p : LevelMap_d a b l f) (q : LevelMap_d b c m g)
    (r : LevelMap_d a c n h) (em : Embedding_d D a c n) (mul : Vertical_d D a l m n) :
    Product_d f g h := by
  intro x y z xy yz
  have xa := (p.arrow.fn.bound_l xy).1
  exact r.entry em xa (mul.1 _ _ _ (.inr xa) (p.level xy) (q.level yz))

end LevelMap_d

end InfinitaryCombinatorics.Jensen.MorassTwo
