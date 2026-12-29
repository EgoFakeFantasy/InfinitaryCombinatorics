import InfinitaryCombinatorics.Principles.SimultaneousSplitting
import InfinitaryCombinatorics.Principles.FixedColorApplications

/-!
# Simultaneous partitions with unchanged club enumerations and colors

For at most τ positive sets of rows, one labelling works for every
sufficiently late column of each set. If there are fewer tests than
the cofinality of the row length, the cutoff is also common.
-/

namespace InfinitaryCombinatorics.coloredGuessIdeal
open Set Cardinal PCF SetIdeal
universe u
variable {τ : Cardinal.{u}} {ι K I : Type u} [LinearOrder K] [SuccOrder K] [WellFoundedLT K]
  [Nonempty I] {S : Set (Point τ)} {f : Point τ → K → Point τ} {c : K → I}

/-- The same labelling and the original row colors are used on all
subdomains. These may overlap and need not exhaust the row domain. -/
theorem simultaneous (hc : Order.cof (Point τ) ≠ ℵ₀)
    (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀) (short : #K < τ)
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (many : #ι ≤ τ) {T : ι → Set (Point τ)} (sub : ∀ i, T i ⊆ S)
    (pos : ∀ i, Positive (coloredGuessIdeal hc S f c) (T i)) :
    ∃ label : Point τ → Point τ, (∀ b, label b ≤ b) ∧ ∀ i, ∃ k₀, ∀ k ≥ k₀,
      FixedColorPartition hc S (T i) (fun a => {δ ∈ T i | label (f δ k) = a}) f c := by
  obtain ⟨hn,bdd⟩ := normal_bounded hc ht hk rows (c := c)
  have data (i : ι) (δ : Point τ) (hd : δ ∈ T i) :
      Monotone (f δ) ∧ (∀ k, f δ k < δ) ∧ ∀ a < δ, ∃ k, a ≤ f δ k := by
    have row := rows δ (sub i hd)
    refine ⟨row.strict.monotone,row.below,?_⟩
    intro a ha
    obtain ⟨k,hk'⟩ := row.above a ha
    exact ⟨k,hk'.le⟩
  obtain ⟨label,low,good⟩ := simultaneous_splitting ht many short
    (fun _ => coloredGuessIdeal hc S f c) (fun _ => hn) (fun _ => bdd) T pos (fun _ => f) data
  refine ⟨label,low,fun i => ?_⟩
  obtain ⟨k₀,h⟩ := good i
  exact ⟨k₀,fun k hk' => of_positive_partition hc rows (sub i) (h k hk')⟩

theorem common_tail (hc : Order.cof (Point τ) ≠ ℵ₀)
    (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀) (short : #K < τ)
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (few : #ι < Order.cof K) {T : ι → Set (Point τ)} (sub : ∀ i, T i ⊆ S)
    (pos : ∀ i, Positive (coloredGuessIdeal hc S f c) (T i)) :
    ∃ (label : Point τ → Point τ) (k₀ : K), (∀ b, label b ≤ b) ∧ ∀ k ≥ k₀, ∀ i,
      FixedColorPartition hc S (T i) (fun a => {δ ∈ T i | label (f δ k) = a}) f c := by
  have many := (few.trans_le (Order.cof_le_cardinalMk _)).trans short
  obtain ⟨label,low,good⟩ := simultaneous hc ht hk short rows many.le sub pos
  choose start tail using good
  have bound : BddAbove (range start) := BddAbove.of_not_isCofinal
    fun h => few.not_ge ((Order.cof_le h).trans mk_range_le)
  obtain ⟨k₀,b⟩ := bound
  exact ⟨label,k₀,low,fun k hk' i => tail i k ((b (mem_range_self _)).trans hk')⟩

end InfinitaryCombinatorics.coloredGuessIdeal
