import InfinitaryCombinatorics.PCF.GeneratorReadoutTransport

/-!
# Same-law transfer from divergent peaks to the original terminal row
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
/-- Neither the terminal value nor an external cut has to be prescribed.
The index law need not be an ultrafilter and need not be a product law. -/
theorem PeakGeneratorGrid.marginal (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun t => e t ∈ H) (hd : HeightDiverges K d') :
    HasTrueCofinality (frame (fun t => finStep (k (e t)) (p (d' t)+1)) K) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k 0) (K.pushforward e)) (length τ) :=
  h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    hs (PeakReadings.point_size hk hp) hK e (fun t => (e t,p (d' t)+1))
    (fun j => (j,0)) (h.same_trace hk hw he hd)

noncomputable section

/-- The table of the retained peaks, not the full array of finite rows. -/
def peakTable (k : Point δ → Cardinal.{u}) (p : ℕ → ℕ) (q : Point δ × ℕ) :=
  finStep (k q.1) (p q.2+1)

end

theorem PeakGeneratorGrid.fixed_column (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hW : W.IsProper) (he : W.Eventually fun q => q.2 = n) :
    HasTrueCofinality (frame (peakTable k p) W) (length τ) ↔
      HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (W.pushforward Prod.fst))
        (length τ) := by
  refine h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    (rowArray_progressive hk hp) (PeakReadings.point_size hk hp)
    hW Prod.fst (fun t => (t.1,p t.2+1)) (fun j => (j,p n+1)) ?_
  intro ν
  exact W.eventually_mono he fun q hq => by simp only [hq]

end InfinitaryCombinatorics.PCF
