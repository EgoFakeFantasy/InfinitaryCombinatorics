import InfinitaryCombinatorics.Invariants.NullBasis
import InfinitaryCombinatorics.MAD.RowPowerComplexity

/-!
# The descriptive lower bound for row powers

Code a double sequence of open subsets of Cantor space by one real.
Reading the code at its own point and complementing the answer gives
an explicit Fσδ set outside Gδσ.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem cantor_fsigma_delta_not_gdelta_sigma :
    ∃ F : ℕ → ℕ → Set (ℕ → Bool), (∀ i j, IsClosed (F i j)) ∧
      ¬ ∃ H : ℕ → ℕ → Set (ℕ → Bool), (∀ i j, IsOpen (H i j)) ∧
        (⋂ i, ⋃ j, F i j) = ⋃ i, ⋂ j, H i j := by
  classical
  obtain ⟨U,hu,base⟩ := Invariants.Cichon.open_sequence
  let O (i j : ℕ) := ⋃ k, U k ∩ {x : ℕ → Bool | x (Nat.pair i (Nat.pair j k)) = true}
  have op (i j : ℕ) : IsOpen (O i j) := by
    refine isOpen_iUnion fun k => (hu k).inter ?_
    exact (isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply (A := fun _ : ℕ => Bool) _)
  refine ⟨fun i j => (O i j)ᶜ,fun i j => (op i j).isClosed_compl,?_⟩
  rintro ⟨H,hH,eq⟩
  let a (n : ℕ) := decide (U n.unpair.2.unpair.2 ⊆ H n.unpair.1 n.unpair.2.unpair.1)
  have bit (i j k : ℕ) : a (Nat.pair i (Nat.pair j k)) = true ↔ U k ⊆ H i j := by
    simp [a]
  have eval (i j : ℕ) : a ∈ O i j ↔ a ∈ H i j := by
    constructor
    · intro h
      obtain ⟨k,hk,hb⟩ := mem_iUnion.mp h
      exact (bit i j k).mp hb hk
    intro h
    obtain ⟨k,hk,hs⟩ := base _ (hH i j) a h
    exact mem_iUnion.mpr ⟨k,hk,(bit _ _ _).mpr hs⟩
  have neg : a ∈ (⋂ i, ⋃ j, (O i j)ᶜ) ↔ a ∉ ⋃ i, ⋂ j, H i j := by
    simp only [mem_iInter,mem_iUnion,mem_compl_iff,eval,not_exists,not_forall]
  rw [eq] at neg
  exact iff_not_self neg

theorem rowPower_not_gdelta_sigma (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ}
    (h : FSigma J) (ha : Admissible J) :
    ¬ ∃ H : ℕ → ℕ → Set (ℕ → Bool), (∀ i n, IsOpen (H i n)) ∧
      codes (rowPower e J) = ⋃ i, ⋂ n, H i n := by
  obtain ⟨F,hF,diag⟩ := cantor_fsigma_delta_not_gdelta_sigma
  obtain ⟨g,hg,test⟩ := rowPower_continuous_reduction e h ha F hF
  rintro ⟨H,hH,eq⟩
  refine diag ⟨fun i n => g ⁻¹' H i n,fun i n => (hH i n).preimage hg,?_⟩
  have pre : (⋂ i, ⋃ n, F i n) = g ⁻¹' codes (rowPower e J) := Set.ext fun x => (test x).symm
  simp only [pre,eq,preimage_iUnion,preimage_iInter]

end InfinitaryCombinatorics.SetIdeal
