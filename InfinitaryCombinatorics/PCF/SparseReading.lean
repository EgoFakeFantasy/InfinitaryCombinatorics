import InfinitaryCombinatorics.PCF.SparseCuts

/-!
# Assembling adaptive cuts from a cover by progressive subproducts

Each support is sent to just one covering chart. A residual support
may be sent to a different chart: its **maximum spectral label**, not
an arbitrary possible cofinality, makes this change harmless.
This extends the cut-reading argument of Abraham–Magidor §5 without
assuming the whole index set progressive.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I P : Type u} {a : I → Cardinal.{u}} {V : Set (Section a)}
  {μ θ L δ : Cardinal.{u}}

/-- No global progressivity is needed. Each small support can be
assigned to a progressive chart and only the full spectrum of each
such chart is charged. The assignment need not respect inclusion. -/
theorem adaptive_of_atlas [Nonempty P] (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (ha : ∀ i, δ < a i) (hm : ℵ₀ ≤ L)
    (hP : #P ≤ L) (C : P → Set I) (hne : ∀ t, (C t).Nonempty)
    (hprog : ∀ t, ∀ i ∈ C t, #(C t) < a i)
    (hcov : ∀ S : Set I, S.Nonempty → #S < δ → ∃ t, S ⊆ C t)
    (hmax : ∀ t ν, OnSupport a (C t) ν → ν ≤ L) :
    ∃ V : Set (Section a), #V ≤ L ∧ AdaptiveCuts a δ V := by
  classical
  let A (t) (i : C t) := a i.val
  have reg (t) (i : C t) : (A t i).IsRegular := hr i.val
  let B := Option (Point L)
  let val : B → Cardinal.{u}
    | none => L
    | some z => (Ordinal.ToType.mk.symm z).val.card
  let b (t : P) (z : B) :=
    if Possible (A t) (val z) then val z else a (hne t).choose
  have ok (t : P) (z : B) : Possible (A t) (b t z) := by
    unfold b
    split
    · assumption
    exact possible_coordinate _ (reg t) ⟨_,(hne t).choose_spec⟩
  have cover (t : P) (ν) (hv : Possible (A t) ν) : ν ∈ range (b t) := by
    have hl := hmax t ν ((possible_restrict_iff hr _).mp hv)
    have ex : ∃ z : B, val z = ν := by
      rcases hl.eq_or_lt with he | hlt
      · exact ⟨none,he.symm⟩
      exact ⟨some (Ordinal.ToType.mk ⟨ν.ord,ord_lt_ord.mpr hlt⟩),
        by simp only [val,OrderIso.symm_apply_apply,card_ord]⟩
    obtain ⟨z,hz⟩ := ex
    exact ⟨z,by simp only [b,hz,if_pos hv]⟩
  choose q f hq hpeak using fun t => cutReading_with_maxima (reg t)
    (fun i => hprog t i.val i.property) (ok t) (cover t)
  choose r hr' using fun t => (hq t).drops
  let S' (t : P) (S : Set I) := (Subtype.val : C t → I) ⁻¹' S
  have trace (t) (S : Set I) (hs : S ⊆ C t) (ν) :
      OnSupport a S ν ↔ OnSupport (A t) (S' t S) ν := by
    have h : S ⊆ range (Subtype.val : C t → I) := fun i hi => ⟨⟨i,hs hi⟩,rfl⟩
    have he := onSupport_image_local (Subtype.val : C t → I) hr (S' t S)
      (τ := ν) (fun i _ => (mk_set_le _).trans_lt (hprog t i.val i.property))
    rw [show (Subtype.val : C t → I) '' S' t S = S from image_preimage_eq_of_subset h] at he
    exact he
  have ne (t) (S : Set I) (hn : S.Nonempty) (hs : S ⊆ C t) :
      (S' t S).Nonempty := ⟨⟨_,hs hn.choose_spec⟩,hn.choose_spec⟩
  have pick (S : Set I) : ∃ t, S.Nonempty → #S < δ → S ⊆ C t := by
    by_cases h : S.Nonempty ∧ #S < δ
    · obtain ⟨t,ht⟩ := hcov _ h.1 h.2
      exact ⟨t,fun _ _ => ht⟩
    exact ⟨Classical.arbitrary P,fun u v => (h ⟨u,v⟩).elim⟩
  choose t ht using pick
  let p (S : Set I) := (t S,q (t S) (S' (t S) S))
  let b' (x : P × B) := b x.1 x.2
  let d (x : P × B) (l : Point (b' x)) : Section a := fun i =>
    if hi : i ∈ C x.1 then f x.1 x.2 l ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  have hdrop : SmallCutReading a b' p d δ := by
    refine ⟨fun v x => r x.1 (fun i => v i.val) x.2,?_⟩
    intro S hS hs v l hl T hT
    have htS := ht S hS hs
    have htT := ht T hT ((mk_le_mk_of_subset inter_subset_left).trans_lt hs)
    have hTS : T ⊆ C (t S) := fun _ h => htS h.1
    have hν := (trace (t T) T htT _).mpr
      (hpeak (t T) _ (ne _ _ hT htT)).1
    refine ((hpeak (t S) _ (ne _ _ hT hTS)).2 _ ((trace (t S) T hTS _).mp hν)).trans_lt ?_
    have heq : S' (t S) T = S' (t S) S ∩
        {i | f (t S) (q (t S) (S' (t S) S)) l i ≤ v i.val} := by
      ext i
      simp only [S',T,mem_preimage,mem_inter_iff,mem_setOf,d,p,dif_pos i.property]
    have hne' := ne _ _ hT hTS
    rw [heq] at hne' ⊢
    exact hr' (t S) _ (ne _ _ hS htS) (fun i => v i.val) l hl hne'
  refine hdrop.adaptive hr hd hu ha (fun x => (ok x.1 x.2).1) ?_ hm univ ?_
    (fun x _ => hmax _ _ ((possible_restrict_iff hr _).mp (ok x.1 x.2)))
    (fun _ _ _ => mem_univ _)
  · intro x
    obtain ⟨i,hi⟩ := (ok _ x.2).lower (reg x.1)
    exact (ha _).trans_le hi
  simp only [mk_univ,mk_prod,B,mk_option,mk_ord_toType,add_one_eq hm,lift_id]
  exact (mul_le_mul' hP le_rfl).trans_eq (mul_eq_self hm)

/-- A single-block cover supplies both the charts and the bound
on their spectra. Repetitions of cardinal labels are allowed. -/
theorem CoverBound.adaptive [Nonempty I] (h : CoverBound (Point μ) θ θ 2 L)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hI : #I ≤ μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hm : ℵ₀ ≤ L) : ∃ V : Set (Section a), #V ≤ L ∧ AdaptiveCuts a (Order.succ θ) V := by
  classical
  obtain ⟨P,hP,hsmall,hcov⟩ := h.pullback (hI.trans_eq (mk_ord_toType _).symm)
  let X := {T : P | T.val.Nonempty}
  let C (t : X) := t.val.val
  have cov (S : Set I) (hn : S.Nonempty) (hs : #S < Order.succ θ) : ∃ t, S ⊆ C t := by
    obtain ⟨T,hT,he⟩ := single_block hn (hcov _ (Order.lt_succ_iff.mp hs))
    exact ⟨⟨⟨T,hT⟩,hn.mono he⟩,he⟩
  let i := Classical.arbitrary I
  obtain ⟨t,_⟩ := cov {i} (singleton_nonempty i)
    (by rw [mk_singleton]; exact (one_lt_aleph0.trans_le ht).trans (Order.lt_succ _))
  letI : Nonempty X := ⟨t⟩
  have hs (t : X) : #(C t) ≤ θ := hsmall _ t.val.property
  refine adaptive_of_atlas hr (isRegular_succ ht) (ht.trans_lt (Order.lt_succ _)) ha hm
    ((mk_set_le _).trans hP) C (fun t => t.property)
    (fun t i _ => (hs t).trans_lt ((Order.lt_succ _).trans (ha i))) cov ?_
  intro t ν hw
  have hν := (possible_restrict_iff hr _).mpr hw
  letI : Nonempty (C t) := Set.nonempty_coe_sort.mpr t.property
  exact hν.le_pointwise.trans (h.pointwise_le (fun i => hr i.val) (hs t)
    (fun i => (Order.lt_succ _).trans (ha _)) (fun i => (hb _).trans_eq (mk_ord_toType _).symm))

/-- Exact covering criterion for an interval of arbitrary size, even
when there are as many distinct labels as the size of the ambient set. -/
theorem sparse_cuts_iff [Nonempty I]
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ) (hI : #I ≤ μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hL : θ < L) :
    (∃ V : Set (Section a), #V ≤ L ∧ AdaptiveCuts a (Order.succ θ) V) ↔
      CoverBound (Point μ) θ θ 2 L := by
  refine ⟨?_,fun h => h.adaptive hr ht hI ha hb (ht.trans hL.le)⟩
  rintro ⟨_,hV,h⟩
  exact h.sparse_cover hr ht hx ha hb hall hV hL

end InfinitaryCombinatorics.PCF
