import InfinitaryCombinatorics.PCF.PacketReflection

/-!
# A closed club of earlier ω+1 labels

High finite packets suffice for the upper half of the ω+1 transfer
at a singular cardinal. We press down a cutoff on each high finite
row and stabilize a finite height bound there. The stationary sets
are allowed to depend on the row. Their *limit-point clubs*, not
the stationary sets themselves, are intersected.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {C : Set (Point δ)}

/-- Press down the cutoff and stabilize the height bound for a
single row. The input stationary set does not need to be closed. -/
theorem stationary_rowPacket (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {T : Set (Point δ)} (hT : PcfProject.Stationary T) (n : ℕ)
    (h : ∀ i ∈ T, ∃ ε < i, ∃ r, RowPacket k B C i n ε r) :
    ∃ E ⊆ T, PcfProject.Stationary E ∧ ∃ ε r, ∀ i ∈ E, RowPacket k B C i n ε r := by
  classical
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose! f hf hex using h
  choose! g hg using hex
  obtain ⟨ε,S,hs,hs',hε⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hT (f := f) hf
  obtain ⟨r,E,he,he',hr⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hs'
  refine ⟨E,he.trans hs,he',ε,r,fun i hi => ?_⟩
  rw [← show f i = ε from hε (he hi),← show g i = r from hr hi]
  exact hg i (hs (he hi))

/-- Every earlier ω+1 coordinate in D belongs to the generator at
every later cut in D. This directly bounds the spectrum supported
by the earlier coordinates. -/
theorem highPackets_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : IsClub C) (h : ∀ i ∈ C, HighPackets k B C i) :
    ∃ D ⊆ C, IsClub D ∧ ∀ i ∈ D, ∀ j ∈ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  unfold HighPackets at h
  choose! w hw' using h
  obtain ⟨N,T,hT,hs,hN⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω w
    (isClub_stationary hcf hC)
  have row (n : ℕ) := stationary_rowPacket (k := k) (B := B) (C := C) hd hu hs (max N n)
    (fun i hi => hw' i (hT hi) _ ((show w i = N from hN hi).trans_le (le_max_left _ _)))
  choose E he he' hex using row
  choose ε r hp using hex
  choose α hα using fun n => exists_gt (ε n)
  let Z (n) := StrictLimitPoints (E n) ∩ Ici (α n)
  have hz (n) : IsClub (Z n) := (strictLimitPoints_isClub hcf
    (stationary_isCofinal (he' n))).inter hcf (PcfProject.isClub_Ici _)
  refine ⟨C ∩ ⋂ n, Z n,inter_subset_left,hC.inter hcf (IsClub.iInter hcf hω hz),?_⟩
  intro i hi j hj hji
  have ha (t) := (hu.trans (hk t)).le
  have hb (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hr := rowArray_regular ha
  obtain ⟨s,hrows⟩ := HighPackets.rows (i := i) (C := C) ⟨w i,hw' i hi.1⟩
    ha hb hB (hw i)
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B (Order.succ (omegaStep (k i)))) ⊆ _)
  apply omegaStep_support (ha j) hr (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro n
  let t := max n s
  have hi' := (mem_iInter.mp hi.2 t).1
  have hj' : ε t < j := (hα t).trans_le (mem_iInter.mp hj.2 t).2
  refine ⟨max N t,(le_max_left n s).trans (le_max_right _ _),?_⟩
  exact RowPacket.reflect hB ((he t).trans hT) hi' hj.1 hj' hji (hp t)
    (fun m hm => hrows m (((le_max_right n s).trans (le_max_right _ _)).trans hm))

end InfinitaryCombinatorics.PCF
