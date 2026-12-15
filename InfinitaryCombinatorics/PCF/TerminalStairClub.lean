import InfinitaryCombinatorics.PCF.TerminalStair

/-!
# Stationary cuts with actual bad terminal cofinality

We consider the negation of the unrestricted conclusion in Gitik,
Schindler and Shelah, Theorem 2.7. The input trace is arbitrary.
Every cut produced here comes from a least illegal value on a further
club, not just a bound on an initial product. The lower branch
forces countable cofinality, a ladder and its simultaneous barriers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- At a cut of uncountable cofinality, the terminal value cannot
undershoot its prescribed successor. No absence of upward escapes
is assumed or inferred. -/
theorem CutLaw.lower_terminal_of_uncountable
    {C : Set (Point δ)} {i : Point δ} {U : Ideal (Point δ)} {τ : Cardinal.{u}}
    (h : CutLaw C i U) (hm : μ.IsSingular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hi : Order.cof (Iio i) ≠ ℵ₀)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    Order.succ (omegaStep (k i)) ≤ τ := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hs := hc.singular hg hl hu (hk i)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hlo := h.lower hc hg hl hs (fun j => rowArray_regular h0 (j,0))
    (base_lt_horizontalRow k 0) ht
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) h.ultra
  have hreg : τ.IsRegular := unique_tcf _ hv ht ▸ hν
  apply Order.succ_le_of_lt
  apply lt_of_le_of_ne _ fun e => (omegaStep_singular (h0 i)).2 (e.symm ▸ hreg).cof_ord
  by_contra! hsmall
  obtain ⟨_,hh⟩ := below_omegaStep hsmall
  obtain ⟨m,hm'⟩ := mem_finStep_interval hlo hh.le
  exact hi (h.stair (m := m.val) hm h0 hp hb hc hg hx hs hw hr (hm' ▸ ht)).1

theorem FiniteRowClub.stationary_terminal_cuts (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hf' := hf
  choose C hC hrow using hf'
  let E := A ∩ ⋂ n, C n
  have hE : IsClub E := hA.inter hcf (IsClub.iInter hcf hω hC)
  have hfE (n : ℕ) (ρ) (ht : ρ < μ)
      (h : OnSupport (fun j => finStep (k j) (n+1)) E ρ) :=
    hrow n ρ ht (h.mono (fun _ h' => mem_iInter.mp h'.2 n))
  refine ⟨E,inter_subset_left,hE,hfE,?_⟩
  intro D hD
  let S := E ∩ D
  have hs := hE.inter hcf hD
  let T := {ν | ν < μ ∧ OnSupport (horizontalRow k 0) S ν ∧ ν ∉ range (horizontalRow k 0)}
  have hx : T.Nonempty := by
    by_contra hn
    exact hbad ⟨S,hs,fun ν hν h => Classical.byContradiction fun h' => hn ⟨ν,hν,h,h'⟩⟩
  obtain ⟨τ,⟨ht,ha,hn⟩,hmin⟩ := wellFounded_lt.has_min T hx
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨i,hi,U,hU,hτ⟩ := terminal_actual_cut ha ht hn h0 hg hc he
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hi)
  have hχ := hc.singular hg hl hu (hk i)
  have hlo := hU.lower hc hg hl hχ (fun j => rowArray_regular h0 (j,0))
    (base_lt_horizontalRow k 0) hτ
  refine ⟨i,⟨strictLimitPoints_mono inter_subset_left hi,hχ,S,inter_subset_left,
    hs,hi,τ,ht,hn,hlo,?_,U,hU,hτ,?_⟩,
    strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
      (strictLimitPoints_mono inter_subset_right hi)⟩
  · intro ν hν hv
    exact Classical.byContradiction fun h => hmin ν ⟨hν.trans ht,hv,h⟩ hν
  by_cases h : τ < omegaStep (k i)
  · obtain ⟨_,hh⟩ := below_omegaStep h
    obtain ⟨m,hm'⟩ := mem_finStep_interval hlo hh.le
    right
    refine ⟨m.val,hm',hU.stair hm h0 hp hb hc hg hi hχ hw ?_ (hm' ▸ hτ)⟩
    exact fun n ρ hρ h => hfE n ρ hρ (h.mono inter_subset_left)
  left
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hU.ultra
  have hr : τ.IsRegular := unique_tcf _ hv hτ ▸ hν
  have hg' : omegaStep (k i) < τ :=
    lt_of_le_of_ne (not_lt.mp h) fun e => (omegaStep_singular (h0 i)).2 (e.symm ▸ hr).cof_ord
  exact lt_of_le_of_ne (Order.succ_le_of_lt hg') fun e => hn ⟨i,e⟩


end InfinitaryCombinatorics.PCF
