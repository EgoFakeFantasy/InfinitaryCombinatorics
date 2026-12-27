import MorassTwoSiteRead

/-! # Internal transfinite choice of marked sites

The choice function sees the entire prefix. All witnesses are
collected in one set in the original first-order model.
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

theoremₛ site_choice (base : Base Z ω κ)
    (og : M.IsOrdinal Γ)
    (step : ∀ h P, M.mem h Γ → SiteRun Z κ B P h →
      ∃ E V j y g, SiteRule_d (pairs Z) κ B D U i x f P h E V j y g) :
    ∃ P, SiteSequence_d (pairs Z) κ B D U i x f Γ P := by
  let I := pairs Z
  let ρ : Env M 7 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1)
    |>.push B |>.push D |>.push U |>.push i |>.push x |>.push f
  let φ : BinarySchema 7 := {code :=
    closedₛ morassTwoNextSite_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextSite_d I κ B D U i x f R z :=
    readₛ morassTwoNextSite_sat_l I Z.1 ..
  obtain ⟨P,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw og φ ρ (by
    intro H R hg seq
    obtain ⟨E,V,j,y,g,u⟩ := step H R hg (SiteSequence_d.read Z sat seq).run
    obtain ⟨z,k⟩ := site_code Z E V j y g
    exact ⟨z,(sat R z).mpr ⟨H,E,V,j,y,g,seq.1.2.2,k,u⟩⟩)
  exact ⟨P,SiteSequence_d.read Z sat run⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
