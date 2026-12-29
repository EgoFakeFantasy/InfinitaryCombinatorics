import Formalizations.PullbackSpectrumMAD.TransitionGeometry

namespace PullbackSpectrumMAD
open Set

structure InnerData {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) where
  B : Set (Set Node)
  C : Set (Set Row)
  C' : Set (Set Row)
  V : Set (Set FullHeight)
  branchIn : range branch ⊆ B
  Bmad : MaxAD B
  Dsub : Distinguished label seed t ⊆ C
  Cmad : MaxAD C
  Cinv : (horizontalAction Node).Invariant C
  Ckind : ∀ a ∈ C, a ∉ Distinguished label seed t → AllowedRow B a
  traceIn : TraceSeed C ⊆ C'
  C'mad : MaxAD C'
  C'inv : (horizontalAction Node).Invariant C'
  C'kind : ∀ a ∈ C', a ∈ TraceSeed C ∨ RowFinite Prod.fst a
  Vad : AD V
  Vinv : heightAction.Invariant V
  Vkind : ∀ a ∈ V, FullTrans a
  Vhits : ∀ s, FullTrans s → s.Infinite → ∃ a ∈ V, (s ∩ a).Infinite

theorem innerData_exists {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
    (t : I → ℤ → L) : Nonempty (InnerData label seed t) := by
  obtain ⟨B,hBin,hB⟩ := branch_completion
  obtain ⟨C,hD,hC,hi,hkind⟩ := completeRows label seed t hB.2
  obtain ⟨C',hTr,hC',hi',hkind'⟩ := completeTraces hC hi
  obtain ⟨V,ha,hv,hk,hh⟩ := fullTrans_family
  exact ⟨⟨B,C,C',V,hBin,hB.2,hD,hC,hi,hkind,hTr,hC',hi',hkind',ha,hv,hk,hh⟩⟩

namespace InnerData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
  (W : InnerData label seed t)

noncomputable def E : Set (Set Height) := heightActors W.C W.C' W.V
noncomputable def D (_W : InnerData label seed t) : Set (Set Row) := Distinguished label seed t
noncomputable def S : Set (Set Source) := leftFamily W.B ∪ rightFamily W.E
noncomputable def T : Set (Set Target) := targetActors W.C W.D W.E

theorem Emad : MaxAD W.E :=
  heightFamily_maximal (fun n => by
    by_cases h : n=0
    · subst n; simpa using W.Cmad
    · simpa [heightAt,h] using W.C'mad) W.Vad W.Vkind W.Vhits

theorem Smad : MaxAD W.S := sumFamily_maxAD W.Bmad W.Emad

theorem Tmad : MaxAD W.T :=
  targetActors_maxAD W.Cmad W.Dsub W.Emad (fun _ ha => heightZero_mem ha)

theorem S_left {b : Set Node} (hb : b ∈ W.B) : sumSet b (∅ : Set Height) ∈ W.S :=
  Or.inl ⟨b,hb,rfl⟩

theorem S_right {u : Set Height} (hu : u ∈ W.E) : sumSet (∅ : Set Node) u ∈ W.S :=
  Or.inr ⟨u,hu,rfl⟩

def Supported (j : ℤ) (v : Set Target) (w : Set Source) : Prop :=
  (transition j ⁻¹' v).Infinite ∧ AlmostSubset (transition j ⁻¹' v) w

def RowOnly (j : ℤ) (u : Set Height) : Prop := ∀ x ∈ u, x.1.1=j

theorem designated_support (i : I) (k j : ℤ) :
    Supported j (sumSet (rowActor label seed t i k) ∅)
      (sumSet (branch (label (t i (j-k)))) ∅) := by
  rw [Supported,transition_pure_left]
  obtain ⟨hi,hs⟩ := rowActor_section label seed t i k j
  exact ⟨sumSet_infinite_left hi,sumSet_almost (subset_almost hs) (subset_almost Subset.rfl)⟩

theorem default_of_rowfinite {u : Set Height} (hu : u ∈ W.E) (hr : RowFinite (fun x : Height => x.1.1) u)
    {j : ℤ} (hf : (rowSection j (gluePart W.C W.D u)).Finite) :
    Supported j (glued W.C W.D u) (sumSet ∅ u) :=
  transition_default hf (W.Emad.1.1 u hu) (shiftRow_rowfinite j hr)

theorem default_of_other {u : Set Height} (hu : u ∈ W.E) {j k : ℤ}
    (hr : RowOnly k u) (hn : j ≠ k)
    (hf : (rowSection j (gluePart W.C W.D u)).Finite) :
    Supported j (glued W.C W.D u) (sumSet ∅ u) := by
  have eq := shiftRow_other hr hn
  exact transition_default hf (W.Emad.1.1 u hu) (by rw [eq]; exact ⟨subset_almost Subset.rfl,subset_almost Subset.rfl⟩)

theorem gluePart_eq_empty_of_trans {u : Set Height} (hu : u.Infinite) (hf : HeightFinite u) :
    gluePart W.C W.D u = ∅ := by
  apply gluePart_empty_of_not
  rintro ⟨a,ha,rfl⟩
  exact hu ((hf 0).subset (fun x hx => ⟨hx,(mem_heightLift.mp hx).1⟩))

theorem gluePart_eq_empty_pos {a : Set Row} {n : ℕ} (hn : n≠0)
    (ha : (heightLift n a).Infinite) : gluePart W.C W.D (heightLift n a) = ∅ := by
  apply gluePart_empty_of_not
  rintro ⟨b,hb,he⟩
  obtain ⟨x,hx⟩ := ha.nonempty
  have h' := mem_heightLift.mp hx
  rw [← he] at hx
  exact hn (h'.1.symm.trans (mem_heightLift.mp hx).1)

theorem empty_rowSection_almost (j : ℤ) : AlmostSubset (rowSection j ∅) ∅ := by
  convert subset_almost (Subset.rfl : (∅ : Set Node) ⊆ ∅) using 1
  ext x
  simp [rowSection]

theorem empty_rowSection_finite (j : ℤ) : (rowSection j ∅).Finite := by
  convert finite_empty (α:=Node) using 1
  ext x; simp [rowSection]

/-- The actual target-to-source transition on every nondistinguished actor.
Outside its possible single supporting row, the label is its own unique
height copy. This provides the precise default required by the cardinal bound. -/
theorem glued_support {u : Set Height} (hu : u ∈ W.E) (j : ℤ) :
    ∃ w ∈ W.S, Supported j (glued W.C W.D u) w ∧
      (¬ RowOnly j u → w = sumSet ∅ u) := by
  have deflt (h : Supported j (glued W.C W.D u) (sumSet ∅ u)) :
      ∃ w ∈ W.S, Supported j (glued W.C W.D u) w ∧
        (¬ RowOnly j u → w = sumSet ∅ u) :=
    ⟨_,W.S_right hu,h,fun _ => rfl⟩
  have humem := hu
  rcases hu with hl|hv
  · obtain ⟨n,a,ha,rfl⟩ := hl
    by_cases h0 : n=0
    · subst n
      have haC : a ∈ W.C := by simpa using ha
      by_cases haD : a ∈ W.D
      · have hglue : gluePart W.C W.D (heightLift 0 a) = ∅ := by
          apply gluePart_empty_of_not
          rintro ⟨b,hb,he⟩
          have hba := heightLift_injective 0 he
          exact hb.2 (hba.symm ▸ haD)
        apply deflt
        obtain ⟨⟨i,k⟩,rfl⟩ := haD
        have hi : (heightLift 0 (rowActor label seed t i k \ Prod.fst ⁻¹' {j})).Infinite := by
          apply heightLift_infinite
          have hr := (rowActor_section label seed t i k (j+1)).1
          refine (rowLift_infinite (j:=j+1) hr).mono ?_
          intro x hx
          have h := mem_rowLift.mp hx
          exact ⟨by simpa [rowSection,← h.1] using h.2,by
            have he := h.1
            change x.1 ≠ j
            omega⟩
        unfold Supported glued
        rw [hglue,transition_preimage,shiftRow_at_zero]
        exact ⟨sumSet_infinite_right hi,sumSet_almost (empty_rowSection_almost j)
          (subset_almost (image_mono sdiff_subset))⟩
      · have hglue := gluePart_at (C:=W.C) (D:=W.D) ⟨haC,haD⟩
        rcases W.Ckind a haC haD with ⟨k,s,rfl,b,hb,hs⟩|hf
        · by_cases hj : j=k
          · subst k
            have hrow : RowOnly j (heightLift 0 (rowLift j s)) := heightLift_single _ _ _
            refine ⟨sumSet b ∅,W.S_left hb,?_ ,fun h => (h hrow).elim⟩
            unfold Supported glued
            rw [hglue,transition_preimage,rowSection_lift,shiftRow_single_zero]
            have hi : s.Infinite := by
              intro hf
              exact (W.Cmad.1.1 _ haC) (hf.image _)
            exact ⟨sumSet_infinite_left hi,sumSet_almost (subset_almost hs) (subset_almost Subset.rfl)⟩
          · apply deflt (W.default_of_other humem (heightLift_single k 0 s) hj ?_)
            rw [hglue,rowSection_lift_other s hj]
            exact finite_empty
        · apply deflt (W.default_of_rowfinite humem (heightLift_rowfinite hf 0) ?_)
          rw [hglue]
          exact rowSection_finite hf j
    · have haC' : a ∈ W.C' := by rwa [heightAt_pos W.C W.C' h0] at ha
      have hglue := W.gluePart_eq_empty_pos h0 (W.Emad.1.1 _ humem)
      rcases W.C'kind a haC' with ⟨k,s,⟨hs,b,hb,rfl⟩,rfl⟩|hf
      · by_cases hj : j=k
        · subst k
          have hrow : RowOnly j (heightLift n (rowLift j (rowSection j b))) := heightLift_single _ _ _
          obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          by_cases hm : m=0
          · subst m
            refine ⟨sumSet ∅ (heightLift 0 b),W.S_right (heightZero_mem hb),?_ ,fun h => (h hrow).elim⟩
            unfold Supported glued
            rw [hglue,transition_preimage,shiftRow_at_succ]
            exact ⟨sumSet_infinite_right (heightLift_infinite (rowLift_infinite hs)),
              sumSet_almost (empty_rowSection_almost j) (subset_almost (image_mono (fun x hx => by
                  have h := mem_rowLift.mp hx
                  simpa [rowSection,← h.1] using h.2)))⟩
          · have hin : heightLift m (rowLift j (rowSection j b)) ∈ W.E :=
              Or.inl ⟨m,_,by simpa [heightAt,hm] using haC',rfl⟩
            refine ⟨sumSet ∅ _,W.S_right hin,?_ ,fun h => (h hrow).elim⟩
            unfold Supported glued
            rw [hglue,transition_preimage,shiftRow_at_succ]
            exact ⟨sumSet_infinite_right (heightLift_infinite (rowLift_infinite hs)),
              sumSet_almost (empty_rowSection_almost j) (subset_almost Subset.rfl)⟩
        · apply deflt (W.default_of_other humem (heightLift_single k n _) hj ?_)
          rw [hglue]
          exact empty_rowSection_finite j
      · apply deflt (W.default_of_rowfinite humem (heightLift_rowfinite hf n) ?_)
        rw [hglue]
        exact empty_rowSection_finite j
  · obtain ⟨v,hv,rfl⟩ := hv
    have hFull := W.Vkind v hv
    have hglue := W.gluePart_eq_empty_of_trans (W.Emad.1.1 _ humem) (halfTrace_heightFinite hFull)
    rcases hFull.2.2 with ⟨k,hk⟩|hf
    · by_cases hj : j=k
      · subst k
        have hrow : RowOnly j (halfTrace v) := fun x hx => hk (natHeight x) hx
        let v' := heightAction.act (0,-1) '' v
        have hv' : v' ∈ W.V := W.Vinv v hv _
        have hu' : halfTrace v' ∈ W.E := Or.inr ⟨v',hv',rfl⟩
        refine ⟨sumSet ∅ _,W.S_right hu',?_ ,fun h => (h hrow).elim⟩
        unfold Supported glued
        rw [hglue,transition_preimage,halfTrace_shiftRow_single hk]
        exact ⟨sumSet_infinite_right (W.Emad.1.1 _ hu'),
          sumSet_almost (empty_rowSection_almost j) (subset_almost Subset.rfl)⟩
      · apply deflt (W.default_of_other humem (fun x hx => hk (natHeight x) hx) hj ?_)
        rw [hglue]
        exact empty_rowSection_finite j
    · have hf' : RowFinite (fun x : Height => x.1.1) (halfTrace v) :=
        fun k => (hf k).preimage natHeight_inj.injOn
      apply deflt (W.default_of_rowfinite humem hf' ?_)
      rw [hglue]
      exact empty_rowSection_finite j

end InnerData
end PullbackSpectrumMAD
