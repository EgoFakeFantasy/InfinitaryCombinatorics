import InfinitaryCombinatorics.PCF.TailPanelGrowth

/-!
# Discard all fallback addresses without losing the true value

We do this inside the very same row-tail sum. The set of
heights on which an extra predicate holds need only be
cofinal at almost all outer sites.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
theorem PanelPacket.support (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    {H : Set (Point δ × ℕ)}
    (he : U.Eventually fun j => IsCofinal {n ∈ L | packetCoord y j n ∈ H}) :
    OnSupport (rowArray k) (packetIndex G L ∩ H) τ := by
  have hb : U.Eventually fun j =>
      IsCofinal {n ∈ L | packetCoord y j n ∈ packetIndex G L ∩ H} := by
    apply U.eventually_mono (U.eventually_and h.chosen he)
    rintro j ⟨⟨a,ha⟩,hc⟩ m
    obtain ⟨n,⟨hL,hH⟩,hn⟩ := hc (max a m)
    exact ⟨n,⟨hL,mem_iUnion₂.mpr ⟨n,hL,y j n,(ha n (max_le_iff.mp hn).1).1,rfl⟩,hH⟩,
      (max_le_iff.mp hn).2⟩
  exact (h.packet.support hk hp hw hB hu.ultra hu.sites ht.value hb).mono inter_subset_right

theorem PanelPacket.finite_rows (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hg : TailWindow k B R i τ G) :
    FiniteRowPacket k (R ∩ Iio i) τ G := by
  refine ⟨hg.finite,fun n t hs => ⟨(hg.labels n t hs).2.1,(hg.labels n t hs).2.2.prefix⟩,
    ?_,fun S hs => ?_⟩
  · apply (belowIdeal _ _).subset_small (hB.generates τ).small
    intro x hx
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
    exact (hg.labels n _ hj).1
  refine (h.support hk hp hw hB hu ht (L := S) (H := univ) ?_).mono inter_subset_left
  apply U.eventually_of_forall
  intro _ m
  obtain ⟨n,hn,hge⟩ := hs m
  exact ⟨n,⟨hn,trivial⟩,hge⟩

end InfinitaryCombinatorics.PCF
