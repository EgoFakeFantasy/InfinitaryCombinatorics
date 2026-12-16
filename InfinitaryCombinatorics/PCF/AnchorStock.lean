import InfinitaryCombinatorics.PCF.ClubScoreLaw

/-!
# Persistent high cuts above each individual anchor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem SharedCutAnchor.enlarge (w : SharedCutAnchor k μ G T p i a)
    (he : T ⊆ E) : SharedCutAnchor k μ G E p i a := by
  obtain ⟨K,hK,hp⟩ := w.anchor
  exact ⟨strictLimitPoints_mono he w.limit,w.countable,w.below,w.early,w.omitted,
    w.avoid,w.own,K,hK.enlarge he,hp⟩

theorem SharedCutAnchor.retarget (w : SharedCutAnchor k μ G E p i a)
    (ha : ∃ K, CutLaw T i K ∧ RowAnchor μ G p K) :
    SharedCutAnchor k μ G T p i a :=
  ⟨ha.choose_spec.1.strict_limit,w.countable,w.below,w.early,w.omitted,w.avoid,w.own,ha⟩

def anchorStock (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (a : ℕ) :
    Set (Point δ) := {p ∈ E | PcfProject.Stationary
      {i | SharedCutAnchor k μ G E p i a}}

end InfinitaryCombinatorics.PCF
