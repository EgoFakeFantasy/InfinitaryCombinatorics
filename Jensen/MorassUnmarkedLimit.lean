import MorassStraightLimit
import MorassDirectLimit

/-! # A straight extension at a limit with no prescribed paths

Use the existing union of old rows. An arrow already occurred before
the limit, so it can be straightened at that very row.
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

theoremₛ Limit.unmarked (ctx : Limit Z D h) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (s : M.SuccessorOf l h) :
    ∃ E w A, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Straighten_d E l ∧ Inclusions_d E l ∧
      ∀ i f, Rd_entry_d i f A ↔ OldMap_d D h i f := by
  obtain ⟨w,wk,b⟩ := ctx.union_width base hk width (ctx.straight_includes st)
  obtain ⟨A,read⟩ := b.registry
  obtain ⟨E,a⟩ := append_row Z D h w A
  have stage := a.stage ctx.toStage (b.at_registry read).1 s
  have step : Straighten_d E l := by
    intro j jl i x y e
    rcases pred_cases Z s jl with rfl|jh
    · obtain ⟨f,⟨ij,_,_,c,m⟩,xy⟩ := e
      obtain ⟨rfl,rfl⟩ := (a.2 _ _).mp c
      obtain ⟨k,kh,n⟩ := (read _ _).mp m
      obtain ⟨g,d,r,t⟩ := st k kh i x y ⟨f,n,xy⟩
      exact ⟨g,⟨ij,_,_,c,(read _ _).mpr ⟨k,kh,d⟩⟩,r,t⟩
    exact a.straight st _ jh _ _ _ e
  refine ⟨E,w,A,a,stage,?_,step,stage.straight_includes step,read⟩
  intro j jl u B d
  rcases pred_cases Z s jl with rfl|jh
  · exact ((a.2 _ _).mp d).1.symm ▸ wk
  exact width _ jh _ _ ((a.1 _ jh _ _).mp d)

end InfinitaryCombinatorics.Jensen.Morass
