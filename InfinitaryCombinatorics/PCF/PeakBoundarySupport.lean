import InfinitaryCombinatorics.PCF.PeakProjectionCompact

/-!
# The boundary of a mixed peak support and its projection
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Delete bounded heights from a relation. -/
def peakTail (R : Set (Point δ × ℕ)) (a : ℕ) :=
  {q ∈ R | a < q.2}

/-- Project *after* deleting bounded heights; a member need not have
an infinite fibre. -/
def peakProjection (R : Set (Point δ × ℕ)) (a : ℕ) :=
  {j | ∃ n > a, (j,n) ∈ R}

theorem peakTail_antitone (R : Set (Point δ × ℕ)) : Antitone (peakTail R) :=
  fun _ _ hab _ hq => ⟨hq.1,hab.trans_lt hq.2⟩

theorem peakProjection_antitone (R : Set (Point δ × ℕ)) :
    Antitone (peakProjection R) := by
  rintro _ _ hab _ ⟨n,hn,he⟩
  exact ⟨n,hab.trans_lt hn,he⟩

theorem PeakGeneratorGrid.terminal_projection (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    (∀ a, OnSupport (horizontalRow k 0) (peakProjection R a) τ) ↔
      ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ (∀ a, U.Eventually (peakProjection R a)) ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) :=
  h.system.readout_compact (rowArray_regular hk) (rowArray_progressive hk hp)
    (PeakReadings.point_size hk hp) (fun j => (j,0)) (peakProjection_antitone R)

theorem PeakGeneratorGrid.table_projection (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧
        (∀ a, W.Eventually (peakTail R a)) ∧
        HasTrueCofinality (frame (peakTable k p) W) (length τ) :=
  h.system.readout_compact (rowArray_regular hk) (rowArray_progressive hk hp)
    (rowArray_progressive hk hp) (fun q => (q.1,p q.2+1)) (peakTail_antitone R)

end InfinitaryCombinatorics.PCF
