import InfinitaryCombinatorics.Constructible.MorassTwoGrowingLift
import MorassTwoTrackLaw

/-! # Finishing a partial entrance in a rooted tower

The upper construction can be chosen before the lower entrance
is completed. Keep the copy of the old lower diagram explicit so
that every old record is preserved by the two new rows.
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

theoremₛ TrackLimit.close (ctx : TrackLimit Z κ D U j a i X s P H F V θ)
    (base : Base Z ω κ) (root : Rooted_d V H) :
    ∃ E T b t, TrackExtension Z κ j i X P H E T b t := by
  obtain ⟨_,_,gh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.seq.1
  obtain ⟨_,_,jt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.low.ord
  obtain ⟨_,_,_,_,_,lift⟩ := ctx.tower.free_front base root ctx.moves gh
  obtain ⟨_,rows⟩ := ctx.rows
  obtain ⟨_,_,d,v⟩ := (ctx.chain rows).limit base ctx.tower.2.2.1 ctx.tower.2.2.2.2.2.1 jt
  obtain ⟨_,w⟩ := lift _ _ d
  exact ⟨_,_,_,_,ctx.advance rows d v w⟩

theoremₛ Tower_d.finish_track (src : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) (root : Rooted_d U H) (start : Outstanding_d i X j D U a s) :
    FinishTrack_d (pairs Z) κ D U j a i X s := by
  apply finish_of_limits base (src.at_index base.ord) start
  intro _ _ _ _ _ ctx
  have kept := ctx.kept ctx.jh (ctx.start ctx.jh)
  exact ctx.close base (kept.1.rooted root Z src.2.2.2.2.1
    src.2.2.2.2.2.1.predecessor_mem ctx.seq.1)

end InfinitaryCombinatorics.Jensen.MorassTwo
