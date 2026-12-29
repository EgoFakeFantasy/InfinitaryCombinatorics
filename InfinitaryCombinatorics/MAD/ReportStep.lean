import InfinitaryCombinatorics.MAD.ReportCoordinates

/-!
# A fixed product for one dependent step

The factor types, topologies, sequences and partial reports are fixed
before the set of indices or any limit is known. Only 𝔟 factors are
used, independently of the number of possible base limits.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Invariants

theorem exists_report_coordinates {K : Type} [TopologicalSpace K]
    [FirstCountableTopology K] [T2Space K] {V : K → Type}
    [∀ y, TopologicalSpace (V y)] [∀ y, FirstCountableTopology (V y)] [∀ y, T2Space (V y)]
    (u : ℕ → K) (v : ∀ y, ℕ → V y) :
    ∃ (Z : boundingNumber.ord.ToType → Type) (T : ∀ i, TopologicalSpace (Z i))
      (w : ∀ i, ℕ → Z i) (r : ∀ i, Z i → Option (Σ y, V y)),
      (∀ i, @FirstCountableTopology (Z i) (T i) ∧ @T2Space (Z i) (T i) ∧
        (CountablyCompactSpace K → (∀ y, CountablyCompactSpace (V y)) →
          @CountablyCompactSpace (Z i) (T i)) ∧
        (CompactSpace K → (∀ y, CompactSpace (V y)) → @CompactSpace (Z i) (T i)) ∧
        (ZeroDimensionalSpace K → (∀ y, ZeroDimensionalSpace (V y)) →
          @ZeroDimensionalSpace (Z i) (T i))) ∧
      (∀ i (p : Z i) (S : Set ℕ), S ∈ @convergenceClass (Z i) (T i) (w i) p →
        ∀ y (t : V y), r i p = some ⟨y,t⟩ →
          S ∈ convergenceClass u y ∧ S ∈ convergenceClass (v y) t) ∧
      ∀ S : Set ℕ, S.Infinite → ∀ y, S ∈ convergenceClass u y →
        ∀ p : ∀ i, Z i, (∀ i, S ∈ @convergenceClass (Z i) (T i) (w i) (p i)) →
          ∃ t : V y, S ∈ convergenceClass (v y) t ∧
            (∃ i, r i (p i) = some ⟨y,t⟩) ∧
            ∀ i, r i (p i) = none ∨ r i (p i) = some ⟨y,t⟩ := by
  let R := ReportFamily.forSequence u
  refine ⟨fun i => (R.factor v i).Point,fun _ => inferInstance,
    fun i => (R.factor v i).seq,fun i => (R.factor v i).report,?_,?_,?_⟩
  · intro i
    have coh := R.coherent v i
    refine ⟨(R.factor v i).firstCountable coh,inferInstance,?_,?_,?_⟩
    · intro base fibres
      exact (R.factor v i).countablyCompact coh
    · intro base fibres
      exact (R.factor v i).compact coh
    · intro base fibres
      exact (R.factor v i).zeroDimensional coh
  · intro i p S lim y t msg
    exact ((R.factor v i).report_sound (y := y) (t := t) (R.coherent v i) lim msg).2
  intro S inf y base p lim
  exact R.read_next v inf base p lim

end InfinitaryCombinatorics.MADTheory
