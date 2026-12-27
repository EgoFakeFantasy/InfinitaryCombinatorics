import Formalizations.CHBracket.TreeTest

/-!
# Boolean-valued trees of a family of embeddings

The order on tree names over comparable bases is exactly inclusion
of the corresponding sets of branches, after pulling back the upper
family along the refinement of the base.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s : WithTop Λ}
  {H : Type} [Preorder H] {G : Segment D s H} {p : Step H} {q : H}

namespace Fibre
variable (F : Fibre s)

variable (G : Segment D s H)

def name (r : H) : Step H where
  base := r
  tree u := G.enc r (F.test u)
  empty := le_antisymm (G.enc_le _ _) ((G.everywhere _ _).mpr fun _ =>
    G.enc_true (F.depends _) (F.flat _) _ ⟨default,has_root _⟩)
  short := by
    intro u v e
    exact G.enc_bound fun _ ⟨z,h⟩ => G.enc_true (F.depends _) (F.flat _) _ ⟨z,e.2 _ h⟩
  perfect u := by
    refine G.enc_bound fun _ h => ?_
    obtain ⟨d,a,b⟩ := F.perfect h
    exact ((G.enc_true (F.depends _) (F.flat _) _ a).meet
      (G.enc_true (F.depends _) (F.flat _) _ b)).mono (le_iSup_of_le d le_rfl)

theorem compare (U : Fibre s) {r v : H} (l : r ≤ v) :
    F.name G r ≤ U.name G v ↔ ∀ x z, F.f x z ∈ range (U.f (G.back l x)) := by
  constructor
  · intro h x z
    apply U.branches
    intro n
    let w := node (F.f x z) n
    have a := G.enc_true (F.depends w) (F.flat w) r
      (x := x) ⟨z,has_node _ n⟩
    exact (G.enc_restrict l (U.depends w) (U.flat w) x).mp (a.mono (h.2 w))
  intro h
  refine ⟨l,fun u => G.enc_bound fun x a => ?_⟩
  obtain ⟨z,e⟩ := a
  obtain ⟨w,k⟩ := h x z
  exact (G.enc_restrict l (U.depends u) (U.flat u) x).mpr ⟨w,k.symm ▸ e⟩

theorem realizes (R : Reading G p q) : R.fibre.name G q ≤ p := by
  refine ⟨R.le,fun u => G.enc_bound fun x h => ?_⟩
  obtain ⟨z,e⟩ := h
  exact R.through_tree x z e

end Fibre

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
