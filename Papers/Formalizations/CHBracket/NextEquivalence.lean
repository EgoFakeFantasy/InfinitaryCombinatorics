import Formalizations.CHBracket.SacksComparison
import Formalizations.CHBracket.ChangeBase
import Formalizations.CHBracket.CollapseComparison
import Formalizations.CHBracket.CutThreads

/-!
# The two-step successor and its complete embedding

First take all perfect-tree names over the previous forcing, then
all names over that two-step forcing for countable partial functions.
The isomorphism to the chart algebra agrees with the natural
embeddings of the previous algebra.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

variable {i : Λ}

abbrev Next (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) :=
  CollapseStep (Trees.Step (Plan D (↑i : WithTop Λ))) OmegaOne (D i)

def nextInclude (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) :
    CompleteLatticeHom (BA D (↑i : WithTop Λ)) (Completion (Next D i)) :=
  CollapseStep.projection.embed.comp Trees.Step.projection.embed

variable (h : NextCut i t) [OrderBot Λ] [WellFoundedLT Λ]

def nextIso : Completion (Next D i) ≃o BA D t :=
  (CollapseStep.change_link (Half.sacks_link (D := D) h)).iso.trans (Half.collapseIso h)

theorem next_commutes (b : BA D (↑i : WithTop Λ)) :
    nextIso h (nextInclude D i b) = includeAt D h.lt.le b := by
  change Half.collapseIso h ((CollapseStep.change_link (I := OmegaOne) (Y := D i)
    (Half.sacks_link h)).iso (CollapseStep.projection.embed (Trees.Step.projection.embed b))) = _
  rw [CollapseStep.change_commutes]
  change Half.collapseIso h (CollapseStep.projection.embed
    (Half.sacksIso h (Trees.Step.projection.embed b))) = _
  rw [Half.sacks_commutes,Half.collapse_commutes]
  apply completion_ext
  intro p
  rw [IsProjection.cone_embed,IsProjection.cone_embed,at_cut]
  rw [Half.prefix_eq]

theorem next_chain (l : s ≤ (i : WithTop Λ)) (b : BA D s) :
    nextIso h (nextInclude D i (includeAt D l b)) = includeAt D (l.trans h.lt.le) b := by
  rw [next_commutes,include_chain]

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
