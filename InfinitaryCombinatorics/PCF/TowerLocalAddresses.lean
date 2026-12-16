import InfinitaryCombinatorics.PCF.StationRowDichotomy

/-!
# Legal addresses for lower terminal and positive row readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

theorem RecurrentPrefixTower.lower_address (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hx : X ⊆ Q)
    (hs : ∀ l, v (s m) l = m) (hβ : β (s 0) = b i) (hb : β (s m) < μ)
    (hv : ν ∈ stationLows k X i M v β (s m)) :
    ν ∈ range (fun n => horizontalRow k n i) ∨
      ν ∈ horizontalRow k m '' stationAddresses k X i M v β s m := by
  have hex := hv
  obtain ⟨hl,e,c,p,_,rfl⟩ := hv
  obtain ⟨W,hw,hv⟩ := p.read hs
  have hμ := hl.trans hb
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hw.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hgt := hw.lower h.continuous h.strict hlim hsing
    (fun l => rowArray_regular h.aleph (l,m)) (base_lt_horizontalRow k m) hv
  have hr : c (s m) ∈ range (horizontalRow k m) := by
    cases m with
    | zero =>
      by_contra hn
      have ht := (hd i W _ (hw.enlarge hx) ⟨hμ,hn,hv⟩).2.1
      exact hl.ne (ht.unique (q.maximum i hi) |>.trans hβ.symm)
    | succ m =>
      exact h.rows m _ hμ ⟨W,hw.ultra,fun hy =>
        (hw.ultra.small_iff_not_eventually _).mp hy
          (W.eventually_mono hw.sites fun _ hz => hc (hx hz.1)),hv⟩
  obtain ⟨t,ht⟩ := hr
  rcases le_or_gt (c (s m)) (horizontalRow k 0 i) with hlo|hhi
  · obtain ⟨n,hn⟩ := h.middle_row
      (true_length_regular (fun j => rowArray_regular h.aleph (j,m)) hw.ultra.1 hv) hgt hlo
    exact Or.inl ⟨n,hn.symm⟩
  have hle : omegaStep (k i) ≤ k t := by
    apply le_of_not_gt
    intro hn
    have hh := omegaStep_singular (h.aleph i)
    apply hhi.not_ge
    rw [← ht]
    cases m with
    | zero => exact Order.succ_le_succ (omegaStep_le hn hh)
    | succ n => exact ((finStep_lt hn hh (n+1)).trans (Order.lt_succ _)).le
  exact Or.inr ⟨t,⟨h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hle),hle,
    by rw [ht]; exact hhi,ht.symm ▸ hex⟩,ht⟩

end InfinitaryCombinatorics.PCF
