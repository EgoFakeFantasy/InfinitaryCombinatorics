import InfinitaryCombinatorics.PCF.RawCutLaw

/-!
# Every fixed late positive row lands inside a genuine address gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
theorem RawCutStripe.gap_row (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E) (hc : X ⊆ C)
    (a : GapAddresses k b T S g) (hs : j ∈ S) (hj : j ∈ cutSlice C i D)
    (hU : CutLaw X j U) (hd : d ≤ n) (hn : 0 < n) :
    ∃ t, j < t ∧ omegaStep (k j) ≤ k t ∧ omegaStep (k t) ≤ omegaStep (k (g j)) ∧
      horizontalRow k 0 j < finStep (k t) (n+1) ∧ finStep (k t) (n+1) < omegaStep (k (g j)) ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k t) (n+1))) := by
  have ht := a.sub hs
  obtain ⟨ν,hν,hl,hb,hv⟩ := p.select q h f hX (Or.inr hj) ht hU (v := fun _ => n+1)
    (fun _ _ => Or.inr (Nat.lt_succ_of_le hd))
  have hμ := hb.trans_lt (q.table.active j (q.active ht)).below
  obtain ⟨t,he⟩ := h.rows n ν hμ ⟨U,hU.ultra,fun hx =>
    (hU.ultra.small_iff_not_eventually _).mp hx
      (U.eventually_mono hU.sites fun _ hy => hc hy.1),hv⟩
  change finStep (k t) (n+1) = ν at he
  rw [← he] at hl hb hv
  have hs' := omegaStep_singular (h.aleph j)
  have hm : omegaStep (k j) ≤ k t := le_of_not_gt fun hy =>
    (finStep_lt hy hs' (n+1)).not_ge ((Order.lt_succ _).trans hl).le
  rw [← a.value j hs] at hb
  have hu : finStep (k t) (n+1) < omegaStep (k (g j)) := by
    have hh := omegaStep_singular (h.aleph (g j))
    apply finStep_lt _ hh
    by_contra! hn'
    have heq : finStep (k t) n = omegaStep (k (g j)) := by
      have hlow : omegaStep (k (g j)) ≤ finStep (k t) n :=
        hn'.trans ((finStep_strictMono _).monotone (Nat.zero_le n))
      exact le_antisymm (Order.succ_le_succ_iff.mp (by rw [finStep_succ] at hb; exact hb)) hlow
    rcases n with _|n
    · exact Nat.lt_irrefl _ hn
    exact hh.not_isRegular (heq ▸ finStep_regular (h.aleph t) n)
  have ht' := lt_trans (base_lt_horizontalRow k (n+1) t) hu
  exact ⟨t,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hm),hm,
    omegaStep_le ht' (omegaStep_singular (h.aleph (g j))),hl,hu,hv⟩

end InfinitaryCombinatorics.PCF
