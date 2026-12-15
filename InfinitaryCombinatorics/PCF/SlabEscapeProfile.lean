import InfinitaryCombinatorics.PCF.AnchoredFloorScreen

/-!
# The next law must avoid the entire old address spectrum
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem FloorCover.mem_cap (h : FloorCover k B (terminalFloor k B R d) i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) {x : Point δ × ℕ}
    (hx : OnSupport (rowArray k) (addressSlab k B R i d) (rowArray k x)) :
    ∃ t ∈ F, x ∈ B (horizontalRow k 0 t) := by
  classical
  obtain ⟨H,hH,hp',ht⟩ := hx
  have he : H.Eventually (addressSlab k B R i d) := (hH.small_or_compl_small _).resolve_left hp'
  obtain ⟨t,ht',hv⟩ := hH.exists_eventually_of_finset_cover
    (P := fun t x => x ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (H.eventually_mono he (by
      intro x h'
      obtain ⟨y,hy,hy'⟩ := h.controls_slab hk hp hB x h'
      exact ⟨y,h.finite.mem_toFinset.mpr hy,hy'⟩))
  exact ⟨t,h.finite.mem_toFinset.mp ht',
    (hB.closed _).subset ⟨H,hH,fun hs => (hH.small_iff_not_eventually _).mp hs hv,ht⟩⟩

theorem FloorCover.terminal_cap (h : FloorCover k B C i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hx : AtTail (horizontalRow k 0) C i (horizontalRow k 0 j)) :
    ∃ t ∈ F, (j,0) ∈ B (horizontalRow k 0 t) := by
  obtain ⟨D,hD,hv⟩ := hx
  obtain ⟨s,hs,he⟩ := h.covers D hD
  have hf (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨u,_|n⟩
    · exact (hp u).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp u).trans (lt_finStep_succ _ _)
  have hz := hD.ultra.pushforward (fun x => (x,0))
  exact ⟨s,hs,(hB.closed _).subset ⟨_,hz,fun hn => (hz.small_iff_not_eventually _).mp hn he,
    (readout_tcf_iff (fun x => (x,0)) (rowArray_regular hk) hf hD.ultra _).mpr hv⟩⟩

end InfinitaryCombinatorics.PCF
