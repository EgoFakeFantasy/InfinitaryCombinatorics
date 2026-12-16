import InfinitaryCombinatorics.PCF.CutHatUnion

/-!
# Read the actual finite depth without selecting a canonical address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.short_level (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (w : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hl : τ < finStep (omegaStep (k i)) (n+1)) :
    ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) w.strict_limit)
  have hs := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hb : omegaStep (k i) < μ := (Order.lt_succ _).trans (q.small_entry h hd (i,0))
  have hf := w.lower h.continuous h.strict hlim hs (h.reading (n+1)).regular
    (base_lt_horizontalRow k (n+1)) ht
  exact finite_level_of_row hs hf hl (q.rows n τ (hl.trans (finStep_lt hb h.singular _))
    ⟨U,w.ultra,fun hh => (w.ultra.small_iff_not_eventually _).mp hh
      (U.eventually_mono w.sites fun _ h' => h'.1),ht⟩)

theorem CutRowData.row_hat (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length τ)) :
    U.Eventually fun j => (j,n) ∈ G τ := by
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  exact ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hu.1 (fun j => (j,n))).mp ht).1

theorem CutRowData.single_hat_of_short (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hl : τ < finStep (omegaStep (k i)) (n+1))
    (hi : ∀ r ≥ n, (i,r+1) ∈ G (horizontalRow k 0 i)) :
    U.Eventually fun j => (j,n+1) ∈ G (horizontalRow k 0 i) := by
  obtain ⟨m,hm,rfl⟩ := h.short_level q hd w ht hl
  exact U.eventually_mono (h.row_hat w.ultra ht)
    fun _ hj => h.system.transitive _ _ (hi _ hm) hj

end InfinitaryCombinatorics.PCF
