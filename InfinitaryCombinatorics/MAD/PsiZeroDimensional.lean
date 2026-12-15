import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Separation.Profinite
import InfinitaryCombinatorics.MAD.SacksWindow
import InfinitaryCombinatorics.MAD.Psi
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.PsiRemainder

/-!
# Sacks indestructibility and the Stone–Čech remainder

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Corollary 5.6 (p. 1350). Splitting the ambient open sets gives the
stronger obstruction that no nonempty preperfect subset can occur in
the Stone–Čech compactification. This conclusion is conditional on
preservation of the very same MAD family, not on an iteration axiom.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set TopologicalSpace MADTheory Forcing

variable {A : Set (Set ℕ)}

/-- Only finitely many of the non-isolated points can occur in this closure. -/
theorem countable_hull (ha : ADFamily A) {b : Set ℕ} (hb : InIdeal A b) :
    (closure (nat '' b : Set (PsiSpace A))).Countable := by
  let G : Set A := Subtype.val ⁻¹' traces A b
  have f : G.Finite := (ideal_traces_finite ha hb).preimage Subtype.val_injective.injOn
  apply ((countable_range (nat (A := A))).union (f.image point).countable).mono
  intro x hx
  cases x with
  | nat n => exact Or.inl (mem_range_self _)
  | point a => exact Or.inr (mem_image_of_mem point
      (show a ∈ G from ⟨a.property,(point_mem_closure_iff a).mp hx⟩))

/-- The image of the compact hull is already closed in the larger space. -/
theorem countable_beta_hull (ha : ADFamily A) {b : Set ℕ} (hb : InIdeal A b) :
    (closure ((stoneCechUnit ∘ nat) '' b : Set (PsiBeta A))).Countable := by
  have k := (compact_closure_iff ha).mpr hb
  have c := (k.image continuous_stoneCechUnit).isClosed
  apply ((countable_hull ha hb).image stoneCechUnit).mono
  apply closure_minimal _ c
  rintro _ ⟨i,hi,rfl⟩
  exact mem_image_of_mem stoneCechUnit (subset_closure (mem_image_of_mem nat hi))

/-- Even a preperfect set outside the remainder suffices. -/
theorem beta_trace (ha : ADFamily A) {K : Set (PsiBeta A)}
    (perfect : Preperfect K) (ne : K.Nonempty) :
    SetIdeal.Katetov (generatedIdeal A) Sacks.trace :=
  Sacks.TraceWindow.reduction
    (denseRange_stoneCechUnit.comp (denseRange_nat ha.1) continuous_stoneCechUnit)
    (fun _ hb => countable_beta_hull ha hb) perfect ne

/-- A top-valued fresh binary name yields a top-valued orthogonal real. -/
theorem beta_new_real (ha : MAD A) {K : Set (PsiBeta A)}
    (perfect : Preperfect K) (ne : K.Nonempty) :
    Sacks.ByNewReal (generatedIdeal A) := by
  have hj : SetIdeal.Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha.1,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  exact (Sacks.new_real_iff_trace hj).mpr (beta_trace ha.1.2 perfect ne)

/-- A direct obstruction, stronger than total disconnectedness. -/
theorem beta_no_preperfect (ha : MAD A)
    (hs : ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥)
    {K : Set (PsiBeta A)} (perfect : Preperfect K) : K = ∅ :=
  not_nonempty_iff_eq_empty.mp fun ne =>
    (Sacks.mad_iff_trace ha).mp hs (beta_trace ha.1.2 perfect ne)

theorem beta_totally_disconnected (ha : MAD A)
    (hs : ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) :
    TotallyDisconnectedSpace (PsiBeta A) := by
  refine ⟨fun s _ con => ?_⟩
  intro x hx y hy
  by_contra ne
  have pp : Preperfect s := IsPreconnected.preperfect_of_nontrivial ⟨x,hx,y,hy,ne⟩ con
  exact (show s.Nonempty from ⟨x,hx⟩).ne_empty (beta_no_preperfect ha hs pp)

/-- Corollary 5.6. Both the compactification and its actual remainder
have a clopen basis; the elementary clopen basis on Ψ alone is not enough. -/
theorem sacks_zero_dimensional (ha : MAD A)
    (hs : ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) :
    IsTopologicalBasis {s : Set (PsiBeta A) | IsClopen s} ∧
      IsTopologicalBasis {s : Set (remainder A) | IsClopen s} := by
  letI := beta_totally_disconnected ha hs
  letI : CompactSpace (remainder A) := isCompact_iff_compactSpace.mp
    (remainder_closed ha.1.2).isCompact
  exact ⟨isTopologicalBasis_isClopen,isTopologicalBasis_isClopen⟩

/-- For a Sacks-indestructible family, the absence of a non-trivial
partitioner now detects a singleton remainder, not just a connected one. -/
theorem sacks_one_point_iff (ha : MAD A)
    (hs : ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) :
    (∃ x : PsiBeta A, remainder A = {x}) ↔
      ∀ (B : Set A) (D : Set ℕ), Partitions B D → B.Finite ∨ (Bᶜ : Set A).Finite := by
  rw [← connected_iff_no_split ha]
  constructor
  · rintro ⟨x,hx⟩
    rw [hx]
    exact isConnected_singleton
  intro con
  letI := beta_totally_disconnected ha hs
  obtain ⟨x,hx⟩ := con.nonempty
  exact ⟨x,(Set.subsingleton_iff_singleton hx).mp con.isPreconnected.subsingleton⟩

end InfinitaryCombinatorics.TBE.PsiSpace
