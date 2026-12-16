import InfinitaryCombinatorics.PCF.ReceiverBlock

/-!
# Limit-of-blocks re-entry at an original countably cofinal station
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

/-- The station is an actual member of the input enumeration; it is
not asserted to belong to any particular witnessing club. -/
structure ReceiverReentry (k : Point δ → Cardinal.{u}) (t q : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  later : t < q
  limit : Order.IsSuccLimit q
  countable : Order.cof (Iio q) = ℵ₀
  jump : omegaSquareStep (k t) ≤ k q
  closed : ∀ ξ < k q, omegaStep ξ < k q
  accumulation : ReceiverAccumulation c σ (k q) Z
  addresses : ∀ j < q, IsCofinal {n ∈ Z | ∃ s ≥ t, j < s ∧ s < q ∧
    c (n+1) = finStep (k s) (a+n+1) ∧ omegaStep (k s) < k q}

theorem ReceiverAccumulation.reentry (r : ReceiverAccumulation c σ χ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hx : k t < χ) (hy : χ < μ)
    (hgap : ∀ ξ < χ, omegaStep ξ < χ) : ∃ q, ReceiverReentry k t q a c σ Z := by
  obtain ⟨l,hl⟩ := he χ hy
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨l,hl.le⟩
  have hq' : χ ≤ k q := hq
  have ht := h.strict.lt_iff_lt.mp (hx.trans_le hq')
  have ha (j : Point δ) (hj : j < q) (b : ℕ) :
      ∃ n ∈ Z, b ≤ n ∧ ∃ s ≥ t, j < s ∧ s < q ∧
        c (n+1) = finStep (k s) (a+n+1) ∧ omegaStep (k s) < χ := by
    have hj' : k j < χ := lt_of_not_ge fun hn => hmin j hn hj
    obtain ⟨n,⟨hn,hγ,hγ'⟩,hb⟩ := r.frequent _ (hgap _ hj') b
    obtain ⟨s,hs,hs'⟩ := p.address n (hγ'.trans hy)
    have hω : omegaStep (k j) < omegaStep (k s) :=
      (hγ.trans_eq hs').trans (finStep_lt_omegaStep _ _)
    have hl' : k s < χ := (lt_finStep_succ _ _).trans (hs'.symm.trans_lt hγ')
    exact ⟨n,hn,hb,s,hs,lt_of_not_ge fun hn' =>
      hω.not_ge (omegaStep_monotone (h.strict.monotone hn')),
      h.strict.lt_iff_lt.mp (hl'.trans_le hq'),hs',hgap _ hl'⟩
  have hlim : Order.IsSuccLimit q := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    refine ⟨⟨_,ht⟩,fun j hj => ?_⟩
    obtain ⟨_,_,_,s,_,hs,hs',_⟩ := ha j hj 0
    exact ⟨s,trivial,hs,hs'⟩
  have hχ : χ = k q := by
    apply le_antisymm hq'
    by_contra! hn
    obtain ⟨j,hj,hj'⟩ := h.continuous q hlim χ hn
    exact hmin j hj'.le hj
  have hstep (m : ℕ) : omegaStep^[m] (k t) < χ := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hgap _ ih
  subst χ
  refine ⟨q,ht,hlim,(h.continuous.cof_eq_at h.strict hlim).symm.trans r.countable,
    ciSup_le (fun m => (hstep m).le),hgap,r,fun j hj b => ?_⟩
  obtain ⟨n,hn,hb,hh⟩ := ha j hj b
  exact ⟨n,⟨hn,hh⟩,hb⟩

end InfinitaryCombinatorics.PCF
