import MorassTwoTrackStops

/-! # Taking the union of towers at a proper limit

The union taken here is the previously constructed union of towers.
The entrance records have not yet been extended to the new row.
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

structure TrackLimit (Z : M.Models ZF) (κ D U j a i X s P H F V θ : M.Domain) : Prop
    extends EntranceRun Z κ D U j a i X s P H where
  jh : M.mem j H
  tower : OpenTower_d (pairs Z) κ F θ V H
  kept : ∀ {k E T b t}, M.mem k H → TrackAt_d P k E T b t → Keeps_d E T k F V

theoremₛ EntranceRun.gather (ctx : EntranceRun Z κ D U j a i X s P H)
    (base : Base Z ω κ) (hk : M.mem H κ) (lim : M.IsLimitOrdinal H) (jh : M.mem j H) :
    ∃ F V θ, TrackLimit Z κ D U j a i X s P H F V θ := by
  obtain ⟨R,c,m⟩ := ctx.towers
  obtain ⟨F,V,p⟩ := c.gather
  obtain ⟨θ,u⟩ := TowerUnion.proper_limit (show TowerUnion Z κ R H F V from ⟨c,p,lim⟩) base hk
  exact ⟨F,V,θ,ctx,jh,u,fun {_ _ _ _ _} l q => p _ l _ _ (m _ _ _ _ _ q)⟩

namespace TrackLimit
variable (ctx : TrackLimit Z κ D U j a i X s P H F V θ)
include ctx

theoremₛ lim : M.IsLimitOrdinal H := ctx.tower.2.1

theoremₛ low : Limit Z F θ := ⟨⟨ctx.tower.2.2.2.1.1,ctx.tower.2.2.2.2.1⟩,ctx.tower.2.2.2.1⟩

theoremₛ stages : Stages_d F V H := ctx.tower.2.2.2.2.2.2.1

theoremₛ spans : Spans_d F V H := ctx.tower.2.2.2.2.2.2.2.1

theoremₛ cof : CofinalRows_d V H θ := ctx.tower.2.2.2.2.2.2.2.2.1

theoremₛ later (lh : M.mem l H) : ∃ k, M.mem k H ∧ Le_d j k ∧ M.mem l k := by
  rcases ctx.seq.1.compare_eq_l Z.1 lh ctx.jh with rfl|e|e
  · obtain ⟨_,kh,jk⟩ := ctx.lim.2.2 _ ctx.jh
    exact ⟨_,kh,.inr jk,jk⟩
  · exact ⟨_,ctx.jh,.inl rfl,e⟩
  obtain ⟨_,kh,lk⟩ := ctx.lim.2.2 _ lh
  exact ⟨_,kh,.inr ((ctx.seq.1.mem kh).transitive _ lk _ e),lk⟩

theoremₛ cell (kh : M.mem k H) (jk : Le_d j k) (p : TrackAt_d P k E T b t) :
    ∃ B, Cell_d V k b B := by
  obtain ⟨_,e⟩ := ((ctx.rule kh p).2.2.1 jk).1
  exact ⟨_,((ctx.kept kh p).1 _ (.inl rfl) _ _).mpr e⟩

end TrackLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
