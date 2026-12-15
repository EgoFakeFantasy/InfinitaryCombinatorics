import InfinitaryCombinatorics.PCF.TailPacketChoice

/-!
# Every late height sees an actual request on almost all sites

The height threshold may vary with the assigned trace plateau.
The inner law stays on the original R below i.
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
theorem TerminalPanel.requests (h : TerminalPanel k μ B R i U V b)
    (hB : JechSystem (rowArray k) B) (hτ : τ < μ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hw : TailWindow k B R i τ G) :
    U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a, ∃ t, PanelRequest k B G V j n t := by
  obtain ⟨a,ha⟩ := hw.cover
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,hy,d,hY,hcut,hread⟩
  refine ⟨max a d,fun n hn => ?_⟩
  have he : (V j).Eventually fun x => (x,n+1) ∈ B τ := by
    apply (V j).eventually_mono hcut.sites
    rintro x ⟨hx,hxi⟩
    exact hB.transitive _ (x,0) (hdom x (hy hx) hxi)
      (hY.tail x hx n (max_le_iff.mp hn).2)
  obtain ⟨s,hs,hv⟩ := ha n (max_le_iff.mp hn).1 (V j) (h.law j) he
  exact ⟨s,hs,hread n _ ((hw.labels n s hs).2.1.trans hτ) hv,hv⟩

structure PanelPacket (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (G : ℕ → Set (Point δ)) (V : Point δ → Ideal (Point δ))
    (F : ℕ → Set (Point δ)) (y : Point δ → ℕ → Point δ) : Prop where
  packet : FinitePacketMap k (R ∩ Iio i) τ B F y
  chosen : U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a, PanelRequest k B G V j n (y j n)

theorem TerminalPanel.packet (h : TerminalPanel k μ B R i U V b)
    (hB : JechSystem (rowArray k) B) (hτ : τ < μ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hw : TailWindow k B R i τ G) (hf : FinitePacketMap k (R ∩ Iio i) τ B F z) :
    ∃ y, PanelPacket k B R i U τ G V (fun n => F n ∪ G n) y := by
  obtain ⟨y,hmap,hy⟩ := hw.preference hf V
  exact ⟨y,hmap,U.eventually_mono (h.requests hB hτ hdom hw) fun j hj =>
    let ⟨a,ha⟩ := hj
    ⟨a,fun n hn => hy j n (ha _ hn)⟩⟩

end InfinitaryCombinatorics.PCF
