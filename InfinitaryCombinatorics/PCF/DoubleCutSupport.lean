import InfinitaryCombinatorics.PCF.SparseSuccessorCuts

/-!
# Why the factors witnessing a jump must be below the cut

A test of the support convention in Gitik–Schindler–Shelah (2006),
Theorem 2.5, p.179. Under SSH the low-spectrum condition holds at all
relevant cuts. If no relation to the cut is required, a constant row
of value κᵢ⁺⁺ meets the ultrafilter equation and sparsity condition.
This is a separation of two readings of the hypotheses; in particular
it does not contradict the theorem with pp-representations.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}} {D : Set (Point δ)}

/-- The array requirements with no support condition. Even the factors
are required to be regular and above δ, and the ultrafilter contains
all tails of the cofinality, not just the cofinite sets. -/
def UnrestrictedRows (k : Point δ → Cardinal.{u}) (D : Set (Point δ)) : Prop :=
  ∃ b : (i : D) → Point (Order.cof (Iio i.val)) → Cardinal.{u},
    (∀ i j, (b i j).IsRegular ∧ δ < b i j) ∧
    (∀ i : D, ∃ U : Ideal (Point (Order.cof (Iio i.val))), U.IsUltrafilterDual ∧
      (∀ j, U.Eventually (fun z => j ≤ z)) ∧
      HasTrueCofinality (frame (b i) U) (length (Order.succ (Order.succ (k i.val))))) ∧
    ∀ j, SparseBelow (fun z : Σ i : D, Point (Order.cof (Iio i.val)) => b z.1 z.2) δ (k j)

/-- Repeating the double successor works for *every* set of limit
indices when there is no below-cut condition. The strict inequality
on the size of the set of distinct values still holds at every j. -/
theorem unrestricted_constant_rows (hd : δ.IsRegular) (hg : StrictMono k) (hb : ∀ i, δ < k i)
    (hD : D ⊆ StrictLimitPoints (univ : Set (Point δ))) : UnrestrictedRows k D := by
  let b (i : Point δ) := Order.succ (Order.succ (k i))
  have hr i : (b i).IsRegular := isRegular_succ
    ((hd.aleph0_le.trans (hb i).le).trans (Order.le_succ _))
  have hlt i : k i < b i := (Order.lt_succ _).trans (Order.lt_succ _)
  refine ⟨fun i _ => b i.val,fun i _ => ⟨hr _,(hb _).trans (hlt _)⟩,?_,?_⟩
  · intro i
    have hl := hD i.property
    obtain ⟨x,hx⟩ := hl.1
    letI : Nonempty (Iio i.val) := ⟨⟨x,hx⟩⟩
    letI : NoMaxOrder (Iio i.val) := ⟨fun y => by
      obtain ⟨z,_,hy,hz⟩ := hl.2 _ y.property
      exact ⟨⟨z,hz⟩,hy⟩⟩
    let X := Point (Order.cof (Iio i.val))
    have hx : ℵ₀ ≤ Order.cof (Iio i.val) := Order.aleph0_le_cof
    have hX : #X ≤ δ := (mk_ord_toType _).trans_le ((Order.cof_le_cardinalMk _).trans
      ((mk_set_le (Iio i.val)).trans_eq (mk_ord_toType _)))
    letI : Nonempty X := mk_ne_zero_iff.mp (by
      rw [show #X = Order.cof (Iio i.val) from mk_ord_toType _]
      exact (aleph0_pos.trans_le hx).ne')
    let J := SetIdeal.ofFilter (Filter.atTop : Filter X)
    have hj : J.IsProper := by
      unfold J
      rw [← SetIdeal.dual_neBot_iff, SetIdeal.dual_ofFilter]
      infer_instance
    obtain ⟨U,hu,he⟩ := exists_ultrafilterDual_ideal_extending J hj
    refine ⟨U,hu,fun j => he _ ?_,constant_tcf (hr i) (hX.trans_lt
      ((hb i).trans (hlt i))) hu.isProper⟩
    exact Filter.mem_of_superset (Filter.mem_atTop j) fun _ h => not_not.mpr h
  intro j
  have hs : #(Iic j) < δ := by
    simpa only [lift_id,Ordinal.cof_toType,hd.cof_ord] using
      smallInitialSegments_ord_toType_of_isRegular hd j
  refine ⟨Iic j,fun i => b i.val,hs,?_⟩
  intro z hz
  exact ⟨⟨z.1.val,(hg.lt_iff_lt.mp ((hlt _).trans hz)).le⟩,rfl⟩

/-- Under SSH the full double-successor spectrum has the stated
maximum at every limit of the index set. -/
theorem ShelahStrong.double_cut_max (ssh : ShelahStrong.{u}) (hd : δ.IsRegular)
    (hg : StrictMono k) (h : ContinuousBelow k) (hb : ∀ i, δ < k i)
    {i : Point δ} (hi : i ∈ StrictLimitPoints D) :
    IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
      Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i)) := by
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi)
  have hm : (k i).IsSingular := ⟨hd.aleph0_le.trans (hb i).le,
    ((h.cof_le hg hi' (aleph0_pos.trans (hd.aleph0_le.trans_lt (hb i)))).trans_eq
      (mk_ord_toType _)).trans_lt (hb i) |>.ne⟩
  let J := D ∩ Iio i
  let a (j : J) := Order.succ (Order.succ (k j.val))
  have hr (j) : (a j).IsRegular := isRegular_succ
    ((hd.aleph0_le.trans (hb _).le).trans (Order.le_succ _))
  have hp (j : J) : #J < a j := ((mk_set_le J).trans_eq
    (mk_ord_toType _)).trans_lt ((hb j).trans ((Order.lt_succ _).trans (Order.lt_succ _)))
  have ha (j : J) : a j < k i := hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt
    (hg j.property.2))
  refine ⟨(ssh.possible_iff hr hp).mpr (Or.inr ⟨k i,⟨hm.pos,?_⟩,rfl⟩),
    fun _ ht => ssh.possible_le_succ hr hp (fun j => (ha j).le) ht⟩
  intro ξ hξ
  obtain ⟨j,hj,hj'⟩ := h _ hi' _ hξ
  obtain ⟨z,hz,hjz,hzi⟩ := hi.2 _ hj
  exact ⟨⟨z,hz,hzi⟩,((hj'.trans (hg hjz)).trans (Order.lt_succ _)).trans (Order.lt_succ _),ha _⟩

/-- Conditional counterexample to treating the displayed equation
alone as a pp-representation. In fact the witness set is club. -/
theorem ShelahStrong.unrestricted_club (ssh : ShelahStrong.{u}) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hg : StrictMono k) (h : ContinuousBelow k) (hb : ∀ i, δ < k i) :
    ∃ D : Set (Point δ), IsClub D ∧ PcfProject.Stationary D ∧ UnrestrictedRows k D ∧
      ∀ i ∈ D ∩ StrictLimitPoints D,
        IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
          Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI : Nonempty (Point δ) := mk_ne_zero_iff.mp (by
    rw [Point,mk_ord_toType]
    exact (aleph0_pos.trans hu).ne')
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hc := strictLimitPoints_isClub hcf
    (show IsCofinal (univ : Set (Point δ)) from fun i => ⟨i,trivial,le_rfl⟩)
  exact ⟨_,hc,isClub_stationary hcf hc,unrestricted_constant_rows hd hg hb (Subset.rfl),
    fun _ hi => ssh.double_cut_max hd hg h hb hi.2⟩

/-- The sequence used for the test is available for every uncountable
regular δ, including aleph fixed points. -/
theorem high_continuous_aleph (hd : δ.IsRegular) :
    ∃ (κ : Cardinal.{u}) (k : Point δ → Cardinal.{u}),
      κ.IsSingular ∧ κ.ord.cof = δ ∧ StrictMono k ∧ ContinuousBelow k ∧
      (∀ i, δ < k i) ∧ (∀ i, k i < κ) ∧ ∀ ξ < κ, ∃ i, ξ < k i := by
  let γ := (Order.succ δ).ord
  let f (j : Ordinal.{u}) := ℵ_ (γ + j)
  have hn : Order.IsNormal f := isNormal_aleph.comp (Ordinal.isNormal_add_right γ)
  let b (i : Point δ) := (Ordinal.ToType.mk.symm i).val
  have hb : StrictMono b := fun _ _ h => Ordinal.ToType.mk.symm.strictMono h
  have hu : ∀ j, δ < f j := fun j => ((Order.lt_succ δ).trans_le
    (le_aleph_ord _)).trans_le (aleph_le_aleph.mpr (le_self_add : γ ≤ γ + j))
  have hl := isSuccLimit_ord hd.aleph0_le
  have he : (f δ.ord).ord.cof = δ := by
    rw [show f δ.ord = ℵ_ (γ + δ.ord) from rfl,ord_aleph,
      Ordinal.cof_omega (Ordinal.isSuccLimit_add γ hl),Ordinal.cof_add γ
        (ord_pos.mpr (aleph0_pos.trans_le hd.aleph0_le)).ne',hd.cof_ord]
  refine ⟨_,f ∘ b,⟨hd.aleph0_le.trans (hu _).le,(he.trans_lt (hu _)).ne⟩,he,
    hn.strictMono.comp hb,?_,fun i => hu _,fun i =>
      hn.strictMono (Ordinal.ToType.mk.symm i).property,?_⟩
  · intro i hi ξ hξ
    have hi' : Order.IsSuccLimit (b i) := by
      apply isSuccLimit_of_mem_strictLimitPoints_univ
      obtain ⟨j,hj⟩ := hi.nonempty_Iio
      refine ⟨⟨_,hb hj⟩,fun z hz => ?_⟩
      let t : Point δ := Ordinal.ToType.mk ⟨z,hz.trans (Ordinal.ToType.mk.symm i).property⟩
      have ht : b t = z := by simp only [b,t,OrderIso.symm_apply_apply]
      obtain ⟨l,htl,hli⟩ := hi.lt_iff_exists_lt.mp (hb.lt_iff_lt.mp (ht.trans_lt hz))
      exact ⟨_,trivial,ht.symm.trans_lt (hb htl),hb hli⟩
    obtain ⟨z,hz,hz'⟩ := (hn.lt_iff_exists_lt hi').mp hξ
    let j : Point δ := Ordinal.ToType.mk ⟨z,hz.trans (Ordinal.ToType.mk.symm i).property⟩
    have hj : b j = z := by simp only [b,j,OrderIso.symm_apply_apply]
    exact ⟨j,hb.lt_iff_lt.mp (hj.trans_lt hz),hz'.trans_eq (congrArg f hj.symm)⟩
  intro ξ hξ
  obtain ⟨z,hz,hz'⟩ := (hn.lt_iff_exists_lt hl).mp hξ
  exact ⟨Ordinal.ToType.mk ⟨z,hz⟩,by simpa only [Function.comp_apply,b,OrderIso.symm_apply_apply]⟩

/-- A simultaneous instance at a singular κ of the prescribed
cofinality. The support-free requirements hold on a club under SSH,
but even the existence of a possibly different sparse below-cut array
on this same club is impossible. -/
theorem ShelahStrong.unrestricted_vs_supported (ssh : ShelahStrong.{u})
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ (κ : Cardinal.{u}) (k : Point δ → Cardinal.{u}) (D : Set (Point δ)),
      κ.IsSingular ∧ κ.ord.cof = δ ∧ StrictMono k ∧ ContinuousBelow k ∧
      (∀ i, δ < k i) ∧ (∀ i, k i < κ) ∧ (∀ ξ < κ, ∃ i, ξ < k i) ∧
      IsClub D ∧ PcfProject.Stationary D ∧ UnrestrictedRows k D ∧
      (∀ i ∈ D ∩ StrictLimitPoints D,
        IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
          Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i))) ∧
      ∀ (X : D → Type u) (b : ∀ i : D, X i → Cardinal.{u}),
        (∀ i, #(X i) ≤ δ) → (∀ i j, (b i j).IsRegular) → (∀ i j, δ < b i j) →
        (∀ j, SparseBelow (fun z : Σ i, X i => b z.1 z.2) δ (k j)) →
        ¬ ∀ i : D, i.val ∈ StrictLimitPoints D →
          OnSupport (b i) {x | b i x < k i.val} (Order.succ (Order.succ (k i.val))) := by
  obtain ⟨κ,k,hm,he,hg,h,hb,ht,hc⟩ := high_continuous_aleph hd
  obtain ⟨D,hD,hs,hr,hk⟩ := ssh.unrestricted_club hd hu hg h hb
  exact ⟨κ,k,D,hm,he,hg,h,hb,ht,hc,hD,hs,hr,hk,fun _ b hx hreg hp hsp hw =>
    sparse_double_rows hd hu hg h hb b hx hreg hp hsp hw hk hs⟩

end InfinitaryCombinatorics.PCF
