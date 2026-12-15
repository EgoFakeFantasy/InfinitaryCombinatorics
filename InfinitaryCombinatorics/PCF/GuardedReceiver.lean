import InfinitaryCombinatorics.PCF.GuardedCompression

/-!
# A later countable-cofinal receiver for every guard schedule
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
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.receiver (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : TerminalDefect k μ U τ) (hf : FiniteRowPacket k (R ∩ Iio i) τ G) :
    ∃ l Z, TailReceiver k i τ G l Z := by
  obtain ⟨Z,χ,hR⟩ := hf.persistent hk
  obtain ⟨t,htlim,rfl,hden⟩ := hR.location hf hk hp hg hc he hw ht.below ht.missing
  have hrep := hR.representable hf hk hp
  have hband := h.all_bands hk hp hg hc hi hs hw ht.missing hf hR
  exact ⟨t,Z,hg.lt_iff_lt.mp (hband 0),htlim,
    (hc.cof_eq_at hg htlim).symm.trans (hR.cof h.finite hk hp).2,hrep.1,hband,
    ⟨ciSup_le (fun n => (hband n).le),hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1)⟩,
    hR,hden⟩

end InfinitaryCombinatorics.PCF
