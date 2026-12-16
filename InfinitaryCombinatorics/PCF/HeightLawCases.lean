import InfinitaryCombinatorics.PCF.ReentryLaw

/-!
# Three cases for each actual free horizontal reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- This test concerns all heights and all free laws, not just the
subtrace attaining the least value. -/
theorem FirstGapLadder.law_cases (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hl : FreeHeights L) (ht : HasTrueCofinality
      (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    (L.Eventually fun n => LandsAt k t a c ν n.down) ∨
      (∃ q, ReentryLaw k t q a c ν L) ∨
      (μ < ν ∧ L.Eventually fun n => μ < c (n.down+1) ∧ c (n.down+1) ≤ ν) := by
  rcases hl.ultra.eventually_or_eventually_not (fun n => c (n.down+1) < μ) with hb|hb
  · obtain ⟨χ,hχ,r⟩ := p.directed_cut hl hb
    have ha := r.accumulation hl p h ht
    have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
      ((Ordinal.cof_toType _).trans hd.cof_ord)
    have hy : χ < μ := hχ.lt_of_ne fun h' => h.uncountable.ne
      (ha.countable.symm.trans ((congrArg (fun ξ : Cardinal.{u} => ξ.ord.cof) h').trans hδ))
    by_cases hc : ∀ ξ < χ, omegaStep ξ < χ
    · exact Or.inr (Or.inl (r.reenters hl p h he ha hy hc))
    exact Or.inl (r.single_block p h ha hy hc)
  have hr := p.late_regular h
  have hp := p.late_width h
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hm := (hl.ultra.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates ν) hl.ultra ht)
  have hv : L.Eventually fun n => μ < c (n.down+1) ∧ c (n.down+1) ≤ ν := by
    apply L.eventually_mono (L.eventually_and hb (show L.Eventually (B ν) from hm))
    intro n hn
    exact ⟨(le_of_not_gt hn.1).lt_of_ne (fun h' =>
      h.singular.not_isRegular (h'.symm ▸ hr n)),(hB.generates ν).le hr hn.2⟩
  refine Or.inr (Or.inr ⟨?_,hv⟩)
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono hv fun _ hh => hn (hh.1.trans_le hh.2))

end InfinitaryCombinatorics.PCF
