import MorassTwoTrackRead

/-! # Choice of a sequence with pairwise comparisons

The step hypothesis is needed for proper initial segments only. This is
the internal transfinite dependent choice theorem of YesMetaZFC, applied
to the graph of the entire history rather than to the last state.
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

theoremₛ track_choice (base : Base Z ω κ)
    (step : ∀ H P, M.mem H κ → EntranceRun Z κ D U j a i X s P H →
      ∃ F V c v, TrackRule_d (pairs Z) κ D U j a i X s P H F V c v) :
    ∃ P, EntranceRun Z κ D U j a i X s P κ := by
  let I := pairs Z
  let ρ : Env M 8 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1)
    |>.push D |>.push U |>.push j |>.push a |>.push i |>.push X |>.push s
  let φ : BinarySchema 8 := {code :=
    closedₛ morassTwoNextTrack_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextTrack_d I κ D U j a i X s R z :=
    readₛ morassTwoNextTrack_sat_l I Z.1 ..
  obtain ⟨P,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro H R hk seq
    obtain ⟨F,V,c,v,u⟩ := step H R hk (EntranceRun.read Z sat seq)
    obtain ⟨z,k⟩ := track_code Z F V c v
    exact ⟨z,(sat R z).mpr ⟨H,F,V,c,v,seq.1.2.2,k,u⟩⟩)
  exact ⟨P,EntranceRun.read Z sat run⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
