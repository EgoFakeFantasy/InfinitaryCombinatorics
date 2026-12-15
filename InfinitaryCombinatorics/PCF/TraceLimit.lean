import InfinitaryCombinatorics.PCF.TraceEscapes

/-!
# Every limit of an escaping sequence jumps two ω-blocks

A law containing the cofinite lower limit of the Uₙ-large sets need
not come with a specified presentation as an ultralimit. We prove the
bound for every such law, not only for one diagonal ultrafilter.
No compatibility of the finite-row ultrafilters is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

variable {A : ℕ → Ideal (Point δ)}

theorem EscapingLaws.proper (h : EscapingLaws k E i d A) :
    ((Ideal.finiteSet ℕ).fubini A).IsProper :=
  fun hs => Ideal.finiteSet_isProper.not_eventually_of_forall_not
    (P := fun n => (A n).Small (fun _ => True)) (fun n => (h n).1.ultra.1) hs

theorem EscapingLaws.limit_law (h : EscapingLaws k E i d A)
    (hu : U.IsUltrafilterDual) (hl : ((Ideal.finiteSet ℕ).fubini A).Le U) :
    CutLaw E i U := by
  refine ⟨hu,hl _ ?_,fun j hj => hl _ ?_⟩
  · exact (Ideal.finiteSet ℕ).eventually_of_forall (fun n => (h n).1.sites)
  exact (Ideal.finiteSet ℕ).eventually_of_forall (fun n => (h n).1.finalSeg j hj)

/-- Every lower-generator test fails eventually along the
sequence of *actual* finite-row laws. -/
theorem TracePlateau.avoid (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ha : EscapingLaws k E i d A)
    (hl : τ < omegaStep (omegaStep (k i))) :
    ((Ideal.finiteSet ℕ).fubini A).Small (fun j => (j,0) ∈ B τ) := by
  obtain ⟨r,hr⟩ := below_omegaStep hl
  apply (Ideal.finiteSet ℕ).eventually_mono (P := fun n => r ≤ n)
  · exact (Ideal.finiteSet_small_iff _).mpr
      ((finite_Iio r).subset (fun _ hn => lt_of_not_ge hn))
  intro n hn
  obtain ⟨hu,m,hm,ν,hν,ht⟩ := ha n
  apply (hu.ultra.small_iff_not_eventually _).mpr
  intro he
  have hle := pairedRow_le_of_generator hk hp hB hu.ultra ht (ρ := τ)
    ((A n).eventually_mono ((A n).eventually_and hu.sites he) fun j hj =>
      hB.transitive _ (j,0) hj.2 (h.tail j hj.1.1 m ((le_max_left _ _).trans hm)))
  have hnm := hn.trans ((le_max_right _ _).trans hm)
  exact hr.not_ge ((((finStep_strictMono _).monotone (Nat.succ_le_succ hnm)).trans hν).trans hle)

theorem TracePlateau.terminal_limit (h : TracePlateau k μ B E d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ha : EscapingLaws k E i d A)
    (hu : U.IsUltrafilterDual) (hl : ((Ideal.finiteSet ℕ).fubini A).Le U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    omegaStep (omegaStep (k i)) < τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  have hle : omegaStep (omegaStep (k i)) ≤ τ :=
    le_of_not_gt (fun hv => ultra_generator hr hp' hg hu ht (hl _ (h.avoid hk hp hB ha hv)))
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hr hu
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  exact lt_of_le_of_ne hle (fun he =>
    (omegaStep_singular ((hk i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))

end InfinitaryCombinatorics.PCF
