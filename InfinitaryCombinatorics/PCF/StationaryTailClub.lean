import InfinitaryCombinatorics.PCF.TraceLimit

/-!
# Stationary-source obstruction for the ω+1 row

A consequence of failure of the conclusion of Gitik–Schindler–Shelah,
Sh:805, Theorem 2.7, under the positive finite-row hypotheses.
The large value is realized on the terminal row with the full tail
filter present, not merely on a bounded part of an initial product.
It need not be a missing label and need not be below μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- A sequence of actual finite-row jumps, together with control
of every site-law extension of its cofinite lower limit. -/
def TailJumpSystem (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (d : ℕ) : Prop :=
  ∃ A, EscapingLaws k E i d A ∧ ∀ U : Ideal (Point δ), U.IsUltrafilterDual →
    ((Ideal.finiteSet ℕ).fubini A).Le U → CutLaw E i U ∧
      ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

/-- Select the trace and the height threshold once. *Every*
stationary subtrace has a stationary set of receiving cuts. -/
theorem FiniteRowClub.stationary_jump_systems (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hn : ¬ OmegaOneClub k μ) :
    ∃ E ⊆ C, PcfProject.Stationary E ∧ ∃ d : ℕ,
      ∀ T ⊆ E, PcfProject.Stationary T →
        PcfProject.Stationary {i ∈ StrictLimitPoints T | TailJumpSystem k T i d} := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨A,hA⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp)
  obtain ⟨E,hE,d,h⟩ := hf.trace_plateau hd hu hk hg hc hw hA hC
  refine ⟨E,hE,h.stationary,d,fun T ht hs => ?_⟩
  have h' := h.restrict hs ht
  refine stationary_mono ?_ (h'.stationary_escapes hm hd hu hk hb hg hc he hw hA hn)
  intro i hi
  obtain ⟨L,hL⟩ := escapingLaws_of_escapes hi.2 d
  refine ⟨hi.1,L,hL,fun U hu' hl => ⟨hL.limit_law hu' hl,?_⟩⟩
  obtain ⟨τ,_,htcf⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hu'
  exact ⟨τ,h'.terminal_limit h0 hp hA hL hu' hl htcf,htcf⟩

/-- The actual terminal row on any given stationary set C has
stationarily many cuts with a tail value above the second ω-limit. -/
theorem FiniteRowClub.stationary_terminal_jumps (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i ∈ StrictLimitPoints C | ∃ U, CutLaw C i U ∧
      ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)} := by
  obtain ⟨E,hE,hs,_,h⟩ := hf.stationary_jump_systems hm hd hu hk hb hg hc he hw hC hn
  refine stationary_mono ?_ (h E Subset.rfl hs)
  intro i hi
  obtain ⟨A,ha,hA⟩ := hi.2
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  obtain ⟨hcut,hv⟩ := hA U hU hl
  exact ⟨strictLimitPoints_mono hE hi.1,U,
    ⟨hU,U.eventually_mono hcut.sites (fun _ hj => ⟨hE hj.1,hj.2⟩),hcut.finalSeg⟩,hv⟩

/-- A test on only the selected terminal factors suffices. Every
tail law is tested on C at the specified cut, but there is no test
on bounded subtraces and no pp bound at kᵢ in this criterion. -/
theorem FiniteRowClub.omega_of_stationary_tail_bound (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary C) (hT : IsClub T)
    (hbnd : ∀ i ∈ T, i ∈ StrictLimitPoints C → ∀ U, CutLaw C i U → ∀ τ,
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
        τ ≤ omegaStep (omegaStep (k i))) : OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨i,⟨hi,U,hU,τ,ht,hv⟩,hit⟩ :=
    hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw hC hn T hT
  exact ht.not_ge (hbnd i hit hi U hU τ hv)

end InfinitaryCombinatorics.PCF
