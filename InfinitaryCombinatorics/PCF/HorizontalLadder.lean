import InfinitaryCombinatorics.PCF.BoundedRowLabels

/-!
# A single ladder preserving the actual horizontal cofinalities

At the first uncountable length we can preserve every horizontal
label below μ at once. Each such label is exact modulo finite on
the new ladder; the original ultrafilter need not live on it.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- One ladder, all rows and an arbitrarily prescribed large
neighborhood. Every original label can be retained as the upper
endpoint, even for rows outside the controlled range. -/
theorem horizontal_ladder (hd : δ = Order.succ ℵ₀)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #(Point δ) < k i)
    (hB : JechSystem (rowArray k) B)
    (ht : τ < μ) (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ν < τ, OnSupport (horizontalRow k 0) E ν →
      ν ∈ range (horizontalRow k 0))
    (hf : ∀ n : ℕ, ∀ ν < μ, OnSupport (horizontalRow k (n+1)) E ν →
      ν ∈ range (horizontalRow k (n+1)))
    (hu : U.IsUltrafilterDual) (hE : U.Eventually E)
    (hτ : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
      (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
      ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually Z →
        ∃ e : ℕ → Point δ, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
          ∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
            (horizontalFloor μ ρ (b n)) (b n) := by
  have hr (n i) : (horizontalRow k n i).IsRegular := rowArray_regular hk _
  have hprog (n i) : #(Point δ) < horizontalRow k n i :=
    (hp i).trans (base_lt_horizontalRow k n i)
  have hne (i) : U ≠ Ideal.excludePoint i := by
    rintro rfl
    exact hn ⟨i,unique_tcf _ (principal_tcf _ (hr 0) i) hτ⟩
  choose b hreg htcf using fun n => ultra_tcf_indexed (hr n) hu
  have hb : b 0 = τ := unique_tcf _ (htcf 0) hτ
  refine ⟨b,hb,htcf,fun ρ hρ Z hZ => ?_⟩
  let B' (n : ℕ) (ν : Cardinal.{u}) := (fun i => (i,n)) ⁻¹' B ν
  have hG (n ν) : Generates (horizontalRow k n) ν (B' n ν) :=
    (hB.generates ν).comap (fun i => (i,n)) (rowArray_regular hk) (hprog n)
  have hle (n) : horizontalFloor μ ρ (b n) ≤ b n := by
    unfold horizontalFloor
    split
    · exact le_rfl
    next h => exact hρ.le.trans (le_of_not_gt h)
  apply synchronized_frechet_trace hr hprog hG hu hne (U.eventually_and hE hZ) htcf hle
  intro n
  apply (horizontal_countable hd hg he ht hl hf hρ hb n).mono
  exact fun _ h => ⟨h.1,h.2.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
