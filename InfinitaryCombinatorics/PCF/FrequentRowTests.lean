import InfinitaryCombinatorics.PCF.OmissionClub

/-!
# Selecting persistent packet windows or complete late escape
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

def FrequentRows (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ n : ℕ, ∃ m ≥ n, ∃ ε < i, ∃ r, RowPacket k B E i m ε r

theorem frequent_rows_step (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary T) (hp : ∀ i ∈ T, FrequentRows k B E i) (n : ℕ) :
    ∃ Y ⊆ T, PcfProject.Stationary Y ∧
      ∃ m ≥ n, ∃ ε r, ∀ i ∈ Y, RowPacket k B E i m ε r := by
  classical
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose! g hg hw using (fun i hi => hp i hi n)
  obtain ⟨m,Q,hQ,hqs,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hs
  obtain ⟨i,hi⟩ := stationary_nonempty hqs
  have hm := (hg i (hQ hi)).trans_eq (he hi)
  obtain ⟨Y,hY,hy,hl⟩ := stationary_rowPacket (k := k) (B := B) (C := E) hd hu hqs m
    (fun i hi => (show g i = m from he hi) ▸ hw i (hQ hi))
  exact ⟨Y,hY.trans hQ,hy,m,hm,hl⟩

def FullRowExit (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (n : ℕ) : Prop :=
  ∀ m ≥ n, RowEscape k E i m

theorem TracePlateau.frequent_or_all (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    PcfProject.Stationary {i ∈ E | FrequentRows k B C i} ∨
      ∃ n, PcfProject.Stationary {i ∈ E | FullRowExit k C i n} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨D,hD,hx⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
  let F := E ∩ (D ∩ StrictLimitPoints E)
  have hF : PcfProject.Stationary F := stationary_inter_isClub hcf h.stationary
    (hD.inter hcf (strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)))
  have aux (i) (hi : i ∈ F) : ∃ n, FullRowExit k C i n := by
    by_contra he
    apply hx i hi.2.1
    refine ⟨hi.1,fun n => ?_⟩
    have hl := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi.2.2)
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
    have hμ := (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
    by_contra hno
    refine he ⟨n,fun m hmn => Classical.byContradiction fun hbad => ?_⟩
    exact hno ⟨m,hmn,(rowPacket_iff_no_escape (fun u => (hu.trans (hk u)).le)
      (fun u => (mk_ord_toType δ).trans_lt (hk u)) hg hc hB hl (h.singular i hi.1)
      hm hμ (hr m)).mpr hbad⟩
  choose! g hg' using aux
  obtain ⟨a,Q,hQ,hqs,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hF
  exact ⟨a,stationary_mono (fun i hi =>
    ⟨(hQ hi).1,(show g i = a from he hi) ▸ hg' i (hQ hi)⟩) hqs⟩

end InfinitaryCombinatorics.PCF
