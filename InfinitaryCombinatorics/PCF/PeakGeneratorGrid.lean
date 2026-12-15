import InfinitaryCombinatorics.PCF.CanonicalSelfRows
import InfinitaryCombinatorics.PCF.AddressLawGuard

/-!
# A common nested grid of pure-row generators
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
structure PeakGeneratorGrid (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ)) (p : ℕ → ℕ) : Prop where
  stationary : PcfProject.Stationary H
  system : JechSystem (rowArray k) G
  grows : ∀ n, n < p n
  tail : ∀ j ∈ H, ∀ n, (j,p n + 1) ∈ G (horizontalRow k 0 j)
  rows : ∀ n, ∀ ν < μ, OnSupport (pairedRow k (fun _ => n)) H ν →
    ν ∈ range (pairedRow k (fun _ => n))
  nested : ∀ i ∈ H, ∀ j ∈ H, j < i → ∀ n, (j,p n+1) ∈ G (finStep (k i) (p n+1))

/-- One more club refinement synchronises every pair of retained sites.
The row anchor is chosen for the ordered pair, not per height. -/
theorem CommonPeakRows.grid (h : CommonPeakRows k S A d p)
    (hc : SelfRowCap k μ G S d) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) :
    ∃ F : Set (Point δ), IsClub F ∧ PeakGeneratorGrid k μ G (A ∩ F) p := by
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club (μ := μ) (k := k) hd hu hk hc.system
    h.stationary (fun n τ ht ho => hc.plateau.rows n τ ht (ho.mono h.sub))
  refine ⟨F,hF,stationary_inter_isClub hcf h.stationary hF,hc.system,
    fun n => lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left n d)) (h.lower n),?_,?_,?_⟩
  · intro j hj n
    exact hc.plateau.tail _ (h.sub hj.1) _ ((Nat.le_add_right d n).trans
      ((Nat.le_succ _).trans (h.lower n)))
  · intro n τ ht ho
    exact hc.plateau.rows n τ ht (ho.mono (inter_subset_left.trans h.sub))
  intro i hi j hj hji n
  obtain ⟨U,hU,ha⟩ := hanchor i hi.2 j hj hji
  exact ha.at_value (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hc.system hU.ultra
    (h.fixed i hi.1 n U hU)
    ((finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (hc.below _ (h.sub hi.1))))

end InfinitaryCombinatorics.PCF
