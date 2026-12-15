import InfinitaryCombinatorics.PCF.ExternalPeakReadings

/-!
# Generator tests on the genuine mixed addresses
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
/-- The selected positions in the original matrix. -/
def peakSites (p : ℕ → ℕ) (x : ℕ → Point δ) (n : ULift.{u} ℕ) : Point δ × ℕ :=
  (x n.down,p n.down + 1)

noncomputable section

/-- Their numerical values are the actual cofinalities of the pure rows. -/
def peakValues (k : Point δ → Cardinal.{u}) (p : ℕ → ℕ) (x : ℕ → Point δ) :=
  rowArray k ∘ peakSites p x

end

theorem PeakReadings.upper (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ULift.{u} ℕ) : peakSites p x n ∈ G τ := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he := terminal_generator_large hk hp h.grid.system hU.ultra (h.terminal _ hU)
  have hv := hU.ultra.pushforward (fun j => (j,p n.down+1))
  have ha : U.Eventually fun j => (j,p n.down+1) ∈ G τ :=
    U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      h.grid.system.transitive _ (j,0) hj.2 (h.grid.tail j hj.1.1 n.down)
  apply ((h.grid.system.closed _).subset : pcfClosure (rowArray k) (G τ) ⊆ _)
  exact ⟨_,hv,fun hn => (hv.small_iff_not_eventually _).mp hn ha,
    (raw_height_iff hk hp hU.ultra (fun _ => p n.down) _).mpr (h.row _ _ hU)⟩

/-- A single generator containing a cofinal set of the mixed addresses
already covers every original terminal position below this cut. -/
theorem PeakReadings.lower (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hf : FreeHeights L) (he : L.Eventually fun n => peakSites p x n ∈ G ν)
    (hj : j ∈ H) (hlt : j < i) : (j,0) ∈ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  by_contra hn
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system hn
  apply hf.ultra.1.not_eventually_of_forall_not _ (L.eventually_and (hf.tail a) he)
  intro n hn'
  have hr := h.grid.cover hk hp hU _ (h.row n.down _ hU) hj hlt
  exact ha _ (hn'.1.trans (h.grid.grows n.down).le)
    (h.grid.system.transitive _ (peakSites p x n) hn'.2 hr)

end InfinitaryCombinatorics.PCF
