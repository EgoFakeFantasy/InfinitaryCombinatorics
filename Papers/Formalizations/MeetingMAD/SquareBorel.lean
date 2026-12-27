import Formalizations.MeetingMAD.SquareIdeal
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

namespace Formalizations.MeetingMAD

open Set

abbrev SquareCode := SquarePoint → Bool

def decodeSquareCode (χ : SquareCode) : Set SquarePoint := {p | χ p = true}

/-- The uniform cap levels form an actual closed-set exhaustion of the
ideal in the product topology on the binary characteristic functions. -/
def squareCapCode (K : ℕ) : Set SquareCode :=
  {χ | ∀ n k, K < k → ¬HasSquare n k (trace SquareDomain (decodeSquareCode χ) n)}

theorem squareSmall_uniform (A : Bank BoxTuple) :
    SquareSmall A ↔ ∃ K, ∀ n k, K < k → ¬HasSquare n k (A n) := by
  constructor
  · rintro ⟨K,N,hN⟩
    refine ⟨max K N,fun n k hk h => ?_⟩
    by_cases hn : N ≤ n
    · exact hN n hn k (by omega) h
    · exact (by omega : ¬ k ≤ n) h.1
  · rintro ⟨K,hK⟩
    exact ⟨K,0,fun n hn k hk => hK n k hk⟩

def BadSquareWitness (K : ℕ) :=
  {W : Finset SquarePoint // ∃ n k, K < k ∧
    HasSquare n k (trace SquareDomain (↑W : Set SquarePoint) n)}

def containsCylinder (W : Finset SquarePoint) : Set SquareCode :=
  ⋂ p ∈ W, {χ | χ p = true}

theorem containsCylinder_isOpen (W : Finset SquarePoint) : IsOpen (containsCylinder W) := by
  unfold containsCylinder
  apply isOpen_biInter_finset
  intro p hp
  change IsOpen ((fun χ : SquareCode => χ p) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete ({true} : Set Bool)).preimage (show Continuous (fun χ : SquareCode => χ p) from continuous_apply p)

theorem mem_containsCylinder {W : Finset SquarePoint} {χ : SquareCode} :
    χ ∈ containsCylinder W ↔ (↑W : Set SquarePoint) ⊆ decodeSquareCode χ := by
  simp [containsCylinder,decodeSquareCode,Set.subset_def]

/-- Every violation of a rank cap is witnessed by finitely many actual
points, all drawn from the same physical finite block. -/
theorem squareCapCode_compl (K : ℕ) :
    (squareCapCode K)ᶜ = ⋃ W : BadSquareWitness K, containsCylinder W.val := by
  classical
  ext χ
  constructor
  · intro h
    change ¬∀ n k, K < k → ¬HasSquare n k (trace SquareDomain (decodeSquareCode χ) n) at h
    push Not at h
    obtain ⟨n,k,hk,hbad⟩ := h
    let B := {p : SquarePoint | p.val.1 = n ∧ p ∈ decodeSquareCode χ}
    have hB : B.Finite := (finite_tag_prefix squareDomain_finite (n+1)).subset
      (fun p hp => by change p.val.1 < n+1; rw [hp.1]; omega)
    let W := hB.toFinset
    have hW : (↑W : Set SquarePoint) = B := hB.coe_toFinset
    have hEq : trace SquareDomain (↑W : Set SquarePoint) n =
        trace SquareDomain (decodeSquareCode χ) n := by
      rw [hW]
      ext a
      constructor
      · rintro ⟨hd,ha⟩
        exact ⟨hd,ha.2⟩
      · rintro ⟨hd,ha⟩
        exact ⟨hd,rfl,ha⟩
    refine Set.mem_iUnion.mpr ⟨⟨W,n,k,hk,by rw [hEq]; exact hbad⟩,?_⟩
    exact mem_containsCylinder.mpr (by rw [hW]; exact fun _ h => h.2)
  · intro h
    obtain ⟨W,hW⟩ := Set.mem_iUnion.mp h
    obtain ⟨n,k,hk,hbad⟩ := W.property
    intro hcap
    have hsub := mem_containsCylinder.mp hW
    exact hcap n k hk (hbad.mono (trace_mono hsub n))

theorem squareCapCode_isClosed (K : ℕ) : IsClosed (squareCapCode K) := by
  rw [← isOpen_compl_iff]
  rw [squareCapCode_compl]
  exact isOpen_iUnion (fun W => containsCylinder_isOpen W.val)

/-- Exact F_sigma statement in the Cantor product on the physical tagged
carrier: a countable union of genuinely closed sets. -/
theorem squareIdeal_closed_exhaustion :
    {χ : SquareCode | squareIdeal.Small (fun p => χ p = true)} =
      ⋃ K : ℕ, squareCapCode K := by
  ext χ
  constructor
  · intro h
    obtain ⟨K,hK⟩ := (squareSmall_uniform _).1 h
    exact Set.mem_iUnion.mpr ⟨K,hK⟩
  · intro h
    obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h
    exact (squareSmall_uniform _).2 ⟨K,hK⟩

theorem squareIdeal_Fsigma :
    ∃ C : ℕ → Set SquareCode, (∀ K, IsClosed (C K)) ∧
      {χ : SquareCode | squareIdeal.Small (fun p => χ p = true)} = ⋃ K, C K :=
  ⟨squareCapCode,squareCapCode_isClosed,squareIdeal_closed_exhaustion⟩

end Formalizations.MeetingMAD