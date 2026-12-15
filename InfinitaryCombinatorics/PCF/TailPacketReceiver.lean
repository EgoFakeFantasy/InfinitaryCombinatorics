import InfinitaryCombinatorics.PCF.TailPacketSupport

/-!
# A countable cofinality receiver strictly beyond the defective cut

The finite family consists only of true tail addresses. Fallback
labels from bounded prefixes are not retained in either the
persistent packet or its density statement.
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
theorem PanelPacket.receiver (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hG : TailWindow k B R i τ G) (hx : ExactPanel k μ B R i U τ V b) :
    ∃ l Z, TailReceiver k i τ G l Z ∧ UniformPacketCut k y U Z (k l) := by
  obtain ⟨Z,χ,hf,hcut⟩ := h.packet.uniform hk hp hw hB hu.ultra hu.sites ht.value
  have hR := h.persistent hk hp hw hB hu ht hcut hf.2.1
  have hF := h.finite_rows hk hp hw hB hu ht hG
  obtain ⟨t,htlim,rfl,hden⟩ := hR.location hF hk hp hg hc he hw ht.below ht.missing
  have hrep := hR.representable hF hk hp
  have hband := h.above hk hp hB hx hu.ultra hcut
  exact ⟨t,Z,⟨hg.lt_iff_lt.mp (hband 0),htlim,
    (hc.cof_eq_at hg htlim).symm.trans (hR.cof hG.finite hk hp).2,hrep.1,hband,
    ⟨ciSup_le (fun n => (hband n).le),hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1)⟩,
    hR,hden⟩,hcut⟩

theorem TailReceiver.true_hits (h : TailReceiver k i τ G l Z)
    (hw : TailWindow k B R i τ G) (ξ : Cardinal.{u}) (hξ : ξ < k l) :
    ∃ a : ℕ, ∀ n ∈ Z, a ≤ n → ∃ j < l, ξ < k j ∧ finStep (k j) (n+1) < τ ∧
      AtTail (pairedRow k (fun _ => n)) R i (finStep (k j) (n+1)) := by
  obtain ⟨a,ha⟩ := h.dense _ hξ
  refine ⟨a,fun n hn hge => ?_⟩
  obtain ⟨j,hj,hx,hl⟩ := ha n hn hge
  exact ⟨j,hl,hx,(hw.labels n j hj).2⟩

end InfinitaryCombinatorics.PCF
