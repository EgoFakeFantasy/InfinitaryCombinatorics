import InfinitaryCombinatorics.PCF.GuardedRowLabels

/-!
# Reflecting the scheduled covers to the original prefix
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
theorem GuardedLabels.catches (h : GuardedLabels k B R i τ q G)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hq : FloorSchedule q)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (ha : TerraceReflection k μ B R T) (hi : i ∈ T) :
    ∀ j ∈ T ∩ Iio i, ∃ a, ∀ n ≥ a, ∃ s ∈ G n, RowTest k B n s j := by
  intro j hj
  obtain ⟨Y,hY,d,hd,V,hV,hread⟩ := ha i hi j hj.1 hj.2
  obtain ⟨m,hm⟩ := hq.2 d
  obtain ⟨a,hc⟩ := h.cover
  refine ⟨max m a,fun n hn => ?_⟩
  have hdn := hm n (max_le_iff.mp hn).1
  have hs : Y ⊆ terminalFloor k B R (q n) := (hd.sub_floor hY).trans (terminalFloor_mono hdn)
  have he : V.Eventually fun t => (t,n+1) ∈ B τ :=
    V.eventually_mono hV.sites fun t hx =>
      hB.transitive _ (t,0) (hdom _ (hY hx.1) hx.2) (hd.tail t hx.1 _ (hdn.trans (hq.1 n)))
  obtain ⟨s,hs',hv⟩ := hc n (max_le_iff.mp hn).2 _ (hV.enlarge hs) he
  exact ⟨s,hs',hread n _ ((h.labels n s hs').2.1.trans ht) hv⟩

end InfinitaryCombinatorics.PCF
