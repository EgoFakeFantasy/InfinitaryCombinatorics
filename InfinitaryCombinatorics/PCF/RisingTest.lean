import InfinitaryCombinatorics.PCF.TerraceTrace

/-!
# An enlarged stationary test set at each prescribed threshold

First fix a threshold d. If the cuts with packets for P d are
stationary, absorb a stationary sample of them into one P e,
e ≥ d. The uniform e does not depend on the final receiver.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.jump_of_no_packets (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hnt : ¬ HighPackets k B E i) : TailJumpSystem k E i d := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hs := hc.singular hg hi hu (hk i)
  obtain ⟨t,hit⟩ := exists_gt i
  obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
  have hμ := (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
  have hesc (n : ℕ) : ∃ m ≥ n, RowEscape k E i m := by
    by_contra he'
    apply hnt
    exact ⟨n,fun m hm' =>
      (rowPacket_iff_no_escape h0 hp hg hc hB hi hs hm hμ (h.rows m)).mpr
        (fun hx => he' ⟨m,hm',hx⟩)⟩
  obtain ⟨A,ha⟩ := escapingLaws_of_escapes hesc d
  refine ⟨A,ha,fun U hU hl => ⟨ha.limit_law hU hl,?_⟩⟩
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun q => rowArray_regular h0 (q,0)) hU
  exact ⟨τ,h.terminal_limit h0 hp hB ha hU hl ht,ht⟩

theorem TraceTerrace.reflector (h : TraceTerrace k μ B C P r)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (d : ℕ) :
    ∃ e ≥ d, ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ C ∩ D, Order.IsSuccLimit i →
      (∀ j ∈ P d ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) ∨
        TailJumpSystem k (P e) i (r e) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  let T := {t ∈ C | HighPackets k B (P d) t}
  by_cases hT : PcfProject.Stationary T
  · have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
      simpa only [mk_nat,lift_aleph0,hco] using
        (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
    choose! m hm' using h.cover
    obtain ⟨b,F,hF,hs,hb'⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω m hT
    let e := max d b
    have ht : PcfProject.Stationary {t ∈ P e | HighPackets k B (P d) t} := by
      refine stationary_mono ?_ hs
      exact fun t hft => ⟨h.mono ((show m t = b from hb' hft).trans_le
        (le_max_right d b)) (hm' t (hF hft).1),(hF hft).2⟩
    obtain ⟨D,hD,hcl⟩ := cross_packet_reflection hd hu hk hB hw ht
    refine ⟨e,le_max_left _ _,D,hD,?_⟩
    intro i hi hl
    by_cases hv : HighPackets k B (P e) i
    · exact Or.inl (hcl i hi.2 hv)
    exact Or.inr ((h.level e).jump_of_no_packets hm hd hu hk hb hg hc hB hl hv)
  simp only [PcfProject.Stationary,not_forall] at hT
  obtain ⟨D,hD,hx⟩ := hT
  refine ⟨d,le_rfl,D,hD,fun i hi hl => Or.inr ?_⟩
  exact (h.level d).jump_of_no_packets hm hd hu hk hb hg hc hB hl
    (fun hpass => hx ⟨i,⟨hi.1,hpass⟩,hi.2⟩)

end InfinitaryCombinatorics.PCF
