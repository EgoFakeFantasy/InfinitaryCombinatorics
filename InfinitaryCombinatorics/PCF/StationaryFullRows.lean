import InfinitaryCombinatorics.PCF.PureAnchorEscape

/-!
# A stationary set of cuts sharing an anchor and a starting height

The input law giving a terminal overshoot need not coincide
with the law obtained by compactness. All of the output rows,
including the terminal row, do use that same latter law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem TracePlateau.stationary_full_rows (hC : TracePlateau k μ B C d)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hbad : ¬ OmegaOneClub k μ) :
    ∃ j ∈ C, ∃ a ≥ d, PcfProject.Stationary
      {i ∈ StrictLimitPoints C | j < i ∧ (j,0) ∉ B (horizontalRow k 0 i) ∧
        ∃ U, CutLaw C i U ∧ RowAnchor μ B j U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club hd hu hk hB hC.stationary hC.rows
  have hs := hf.stationary_terminal_jumps hm hd hu hk hb hg hc he hw
    (stationary_inter_isClub hcf hC.stationary hF) hbad
  let Z := {i ∈ StrictLimitPoints (C ∩ F) | ∃ V, CutLaw (C ∩ F) i V ∧
    ∃ τ, omegaStep (omegaStep (k i)) < τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)}
  have aux (i) (hi : i ∈ Z) : ∃ j < i, j ∈ C ∧ (j,0) ∉ B (horizontalRow k 0 i) ∧
      ∃ a ≥ d, ∃ U, CutLaw C i U ∧ RowAnchor μ B j U ∧ ∃ τ, FullRowsOn k U i a τ := by
    have hi' := strictLimitPoints_subset_of_dirSupClosed hF.dirSupClosed
      (strictLimitPoints_mono inter_subset_right hi.1)
    have hl := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi.1)
    obtain ⟨V,hV,τ,hlt,ht⟩ := hi.2
    have hh : horizontalRow k 0 i < τ := (finStep_lt_omegaStep (omegaStep (k i)) 1).trans hlt
    obtain ⟨j,hj,hji,hn⟩ := missing_anchor_of_jump h0 hp hB hV ht hh
    obtain ⟨W,hW,hj'⟩ := hanchor i hi' j hj hji
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨l,hc',htl⟩ := stationary_isCofinal hC.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htl)) (hC.singular l hc')).trans_lt (hb l)
    obtain ⟨a,ha,hτ⟩ := hj'.all_late h0 hp hm hμ hg hc (hc.singular hg hl hu (hk i))
      hw hB hC hW hn
    exact ⟨j,hji,hj.1,hn,a,ha,W,hW,hj',hτ⟩
  choose! f hf' hfj hfn hfa using aux
  obtain ⟨j,Y,hY,hy,hyj⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs (f := f) hf'
  choose! g hg' hv using hfa
  obtain ⟨a,L,hL,hl,hla⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi⟩ := stationary_nonempty hl
  have hi' := hY (hL hi)
  refine ⟨j,(show f i = j from hyj (hL hi)) ▸ hfj i hi',a,
    (hg' i hi').trans_eq (hla hi),stationary_mono ?_ hl⟩
  intro t ht
  have ht' : t ∈ Z := hY (hL ht)
  rw [← show f t = j from hyj (hL ht),← show g t = a from hla ht]
  exact ⟨strictLimitPoints_mono inter_subset_left ht'.1,hf' t ht',hfn t ht',hv t ht'⟩

end InfinitaryCombinatorics.PCF
