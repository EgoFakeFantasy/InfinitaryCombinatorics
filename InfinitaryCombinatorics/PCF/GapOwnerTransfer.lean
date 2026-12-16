import InfinitaryCombinatorics.PCF.GapGeneratorOrder

/-!
# Owner values exclude every lower actual generator on a forward gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- The height at a raw station is the height chosen by its
owner. Zero is the terminal row; positive numbers are literal
finite successor heights. -/
theorem OrderedGap.raw_lower (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually E)
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν))
    (hτ : τ < μ) (hlt : τ < ν) :
    U.Eventually fun l => (l,r (q l)) ∉ G τ := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hn := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi (hu.pushforward q) (fun j => (j,r j))).mp ht).2 τ hlt
  have h : U.Eventually (fun l => τ < μ → (l,r (q l)) ∈ G τ → (q l,r (q l)) ∈ G τ) :=
    hle _ (w.pointwise ha hw hG he r (fun _ => τ))
  have hm : U.Eventually (fun l => (q l,r (q l)) ∉ G τ) := hn
  exact U.eventually_mono (U.eventually_and h hm) fun _ hl hz => hl.2 (hl.1 hτ hz)

/-- If the owner really reads a value below the ambient cutoff,
a single positive test is necessary and sufficient for its
reproduction on the full refined law. The negatives are automatic. -/
theorem OrderedGap.common_iff (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually E)
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν)) (hn : ν ≤ μ) :
    HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U) (length ν) ↔
      U.Eventually (fun l => (l,r (q l)) ∈ G ν) := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have h := hG.readout_iff (τ := ν) (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hu (fun l => (l,r (q l)))
  exact ⟨fun ht' => (h.mp ht').1,fun hh => h.mpr ⟨hh,
    fun _ hlt => w.raw_lower ha hp hw hG he hu hle ht (hlt.trans_le hn) hlt⟩⟩

end InfinitaryCombinatorics.PCF
