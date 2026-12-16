import InfinitaryCombinatorics.PCF.StrictBlockRise

/-!
# A strict stationary two-block obstruction to the terminal transfer
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Any prescribed stationary S supplies the actual ladder entries.
The cut need not belong to S and the ladder need not be large for
the law used to construct it. -/
theorem FiniteRowClub.stationary_strict_ladders (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ e c, StrictBlockLadder k S i a e c} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,hT,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system
    (stationary_inter_isClub hcf hS H.ambient)
  obtain ⟨a,ha,hs⟩ := q.countable_full_rows h H.ambient hd hf he hbad
  refine ⟨a,PcfProject.stationary_mono ?_ hs⟩
  rintro i ⟨hi,W,hW,τ,p⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ T) hW.strict_limit)
  obtain ⟨e,c,w⟩ := p.strict_ladder h q ha hW hi
  have hsub : T ⊆ S := hT.trans inter_subset_left
  exact ⟨strictLimitPoints_mono hsub hW.strict_limit,hi,hc.singular hg hl hu (hk i),
    (hc.cof_eq_at hg hl).trans hi,e,c,w.monotone hsub⟩

/-- Ordinary pp, strictly above the second omega block, on a
stationary set of cuts of countable cofinality. -/
theorem FiniteRowClub.stationary_strict_pp (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧
      (k i).ord.cof = ℵ₀ ∧ omegaStep (omegaStep (k i)) < pseudopower (k i)} := by
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro A hA
    obtain ⟨j,hj,_⟩ := hA.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨_,hs⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad hS
  apply PcfProject.stationary_mono _ hs
  rintro i ⟨_,hi,hs',hcf,_,_,p⟩
  exact ⟨hi,hs',hcf,p.strict_pp⟩

theorem FiniteRowClub.omega_of_countable_two_block_cap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A)
    (hcap : ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → (k i).IsSingular → (k i).ord.cof = ℵ₀ →
      pseudopower (k i) ≤ omegaStep (omegaStep (k i))) :
    OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨i,⟨hi,hs,hcf,ht⟩,ha⟩ :=
    stationary_meets_club (hf.stationary_strict_pp hm hd hu hk hb hg hc he hw hn) hA
  exact ht.not_ge (hcap _ ha hi hs hcf)

end InfinitaryCombinatorics.PCF
