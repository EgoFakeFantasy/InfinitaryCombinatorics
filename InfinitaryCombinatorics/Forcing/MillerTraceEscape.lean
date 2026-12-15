import InfinitaryCombinatorics.Forcing.MillerTraceUnbounded

/-!
# The complete local Miller-trace criterion

Chodounský–Guzmán, Theorem 6(2), Corollary 13 (Hrušák–Zapletal).
One Boolean name in each direction, on exactly the original condition.
The proof reuses the existing ground-path realization from
MadMillerUnbounded rather than a separate abstract forcing framework.
-/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set SetIdeal IdealEscape

variable {B : Type} [CompleteBooleanAlgebra B] {p : B}

private theorem truncate_word {v : ℕ → ℕ → B} (hv : PartitionName v)
    (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ) {W : Set (List ℕ)}
    (hW : trace.Small (· ∈ W)) (score : List ℕ → ℕ) {q : B}
    (qp : q ≤ p) (pos : q ≠ ⊥) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ k, ∀ s ∈ W, k ≤ score s → r ⊓ word v s = ⊥ := by
  have l := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (trace_avoidance hv ub hW score))
  rw [compl_iInf] at l
  obtain ⟨k,hk⟩ := compatible_piece pos (qp.trans l)
  refine ⟨_,inf_le_left,hk,k,fun s hs le => ?_⟩
  rw [← disjoint_iff,← le_compl_iff_disjoint_right]
  exact inf_le_right.trans (compl_le_compl (le_iSup_of_le s
    (le_iSup_of_le hs (le_iSup_of_le le le_rfl))))

theorem word_witness {v : ℕ → ℕ → B} (hv : PartitionName v)
    (ub : ∀ g, p ≤ (leStar v (checkName B g))ᶜ) :
    Witness trace p (word v) := by
  intro W hW
  constructor
  · intro q qp pos
    obtain ⟨r,rq,nz,k,hk⟩ := truncate_word hv ub hW List.length qp pos
    obtain ⟨s,hs⟩ := compatible_piece nz (le_top.trans_eq (word_total hv k).symm)
    obtain ⟨eq,hit⟩ := positive_inf_join hs
    exact ⟨s,fun sW => hit (hk s sW eq.ge),fun e =>
      hit (bot_unique ((inf_le_inf_right _ rq).trans_eq e))⟩
  intro q qp pos
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat (List ℕ)
  obtain ⟨r,rq,nz,k,hk⟩ := truncate_word hv ub hW j qp pos
  exact ⟨r,rq,nz,j ⁻¹' Iio k,(finite_lt_nat k).preimage hj.injOn,
    fun s hs out => hk s hs (le_of_not_gt out)⟩

/-- Destroying the Kσ trace is equivalent on every Boolean part to
adding a real eventually bounded by no ground function. -/
theorem miller_trace_iff :
    Destroyed trace p ↔
      ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ g, p ≤ (leStar v (checkName B g))ᶜ := by
  refine ⟨unbounded_of_destroyed,?_⟩
  rintro ⟨v,hv,ub⟩
  exact ⟨word v,word_witness hv ub⟩

/-- No positive part of a bounding algebra destroys this trace. -/
theorem bounding_preserves_trace (bound : OmegaBounding B) (nz : p ≠ ⊥) :
    ¬ Destroyed trace p := by
  intro hd
  obtain ⟨v,hv,ub⟩ := miller_trace_iff.mp hd
  obtain ⟨q,qp,nq,g,hg⟩ := bound v hv p nz
  have l : q ≤ leStar v (checkName B g) := by
    rw [leStar_ground_right hv]
    exact le_iSup_of_le 0 (le_iInf fun i => le_iInf fun _ => hg i)
  exact nq (bot_unique ((le_inf l (qp.trans (ub g))).trans inf_compl_eq_bot.le))

/-- Use the original natural-number destruction predicate, rather than
changing either the ideal or the Boolean condition. -/
theorem destroy_reduced {I : SetIdeal ℕ} (hI : Admissible I)
    (red : Katetov I trace) (hd : Destroyed trace p) : Destroys I p := by
  obtain ⟨v,hv,ub⟩ := miller_trace_iff.mp hd
  exact from_unbounded hI red hv ub

end InfinitaryCombinatorics.Forcing.MadMiller
