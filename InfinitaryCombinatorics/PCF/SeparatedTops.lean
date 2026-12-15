import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.PCF.TerminalFission

/-!
# Interleaving prefix maxima and ambient factors

Uniqueness at a cut lets one close below a single function.
The resulting separation is uniform in the witnessing ultrafilters
and surviving subtraces.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

def SeparatedDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (R : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw R i U → TerminalDefect k μ U τ → ∀ j ∈ R, i < j → τ < k j

theorem DominantTrace.separate (h : DominantTrace k μ B E R)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ DominantTrace k μ B E T ∧ SeparatedDefects k μ T := by
  classical
  have aux (i) : ∃ j, ∀ U τ, CutLaw R i U → TerminalDefect k μ U τ → τ < k j := by
    by_cases hy : ∃ U τ, CutLaw R i U ∧ TerminalDefect k μ U τ
    · obtain ⟨U,τ,hU,ht⟩ := hy
      obtain ⟨j,hj⟩ := he τ ht.below
      refine ⟨j,fun V ν hv hν => ?_⟩
      exact ((h i V ν hv hν).2.1.unique (h i U τ hU ht).2.1).trans_lt hj
    exact ⟨i,fun U τ hU ht => (hy ⟨U,τ,hU,ht⟩).elim⟩
  choose g hbound using aux
  obtain ⟨K,hK,hcl⟩ := club_closed_below hd hu g
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine ⟨R ∩ K,inter_subset_left,hR.inter hcf hK,
    fun i U τ hU => h i U τ (hU.enlarge inter_subset_left),?_⟩
  exact fun i U τ hU ht j hj hlt =>
    (hbound i U τ (hU.enlarge inter_subset_left) ht).trans (hg (hcl j hj.2 i hlt))


end InfinitaryCombinatorics.PCF
