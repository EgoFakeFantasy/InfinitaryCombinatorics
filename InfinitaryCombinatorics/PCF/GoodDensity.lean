import InfinitaryCombinatorics.PCF.SquareScale

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
universe u
variable {X I : Type u} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X] [Nonempty X]
variable [LinearOrder I] {a : I → Cardinal.{u}} {κ θ : Cardinal.{u}}

omit [Nonempty X] [WellFoundedLT X] in
/-- Within any club, build a sequence whose every point dominates all
its predecessors on a tail depending on that point. -/
theorem TailScale.sequence_in_club (F : TailScale a X) (ha : Factors a κ)
    (hθ : θ < κ) (hcf : θ < Order.cof X) {D : Set X} (hd : IsClub D) :
    ∃ g : Point θ → X, StrictMono g ∧ range g ⊆ D ∧
      ∀ t, ∃ i, ∀ j ≥ i, ∀ s < t, F.seq (g s) j < F.seq (g t) j := by
  classical
  have step (t : Point θ) (v : ∀ s, s < t → X) :
      ∃ z ∈ D, (∀ s h, v s h < z) ∧
        ∃ i, ∀ j ≥ i, ∀ s h, F.seq (v s h) j < F.seq z j := by
    let e (s : Iio t) := v s.val s.property
    have hsize : #(range e) ≤ θ := mk_range_le.trans
      ((mk_set_le _).trans (mk_ord_toType θ).le)
    obtain ⟨b,hb⟩ := F.uniform_bound ha (hsize.trans_lt hθ)
    have hn : ¬ IsCofinal (range e) := fun h => hcf.not_ge ((Order.cof_le h).trans hsize)
    unfold IsCofinal at hn
    push Not at hn
    obtain ⟨u,hu⟩ := hn
    obtain ⟨c,hc⟩ := exists_gt b
    obtain ⟨z,hz,hcz⟩ := hd.isCofinal (max u c)
    obtain ⟨hu',hc'⟩ := max_le_iff.mp hcz
    obtain ⟨i,hi⟩ := hb.later F.increasing (hc.trans_le hc')
    exact ⟨z,hz,fun s h => (hu _ (mem_range_self (f := e) ⟨s,h⟩)).trans_le hu',
      i,fun j hj s h => hi j hj _ (mem_range_self (f := e) ⟨s,h⟩)⟩
  let g : Point θ → X := WellFounded.fix wellFounded_lt
    (fun t prev => (step t prev).choose)
  have eq (t) : g t = (step t (fun s _ => g s)).choose := WellFounded.fix_eq _ _ _
  have spec (t) : g t ∈ D ∧ (∀ s < t, g s < g t) ∧
      ∃ i, ∀ j ≥ i, ∀ s < t, F.seq (g s) j < F.seq (g t) j := by
    rw [eq t]
    exact (step t (fun s _ => g s)).choose_spec
  exact ⟨g,fun s t h => (spec t).2.1 s h,range_subset_iff.mpr fun t => (spec t).1,
    fun t => (spec t).2.2⟩

/-- Every intermediate regular cofinality above the number of coordinates
supports stationarily many good points, without square. -/
theorem TailScale.good_stationary (F : TailScale a X) (ha : Factors a κ)
    (hr : θ.IsRegular) (hi : #I < θ) (hθ : θ < κ) (hcf : θ < Order.cof X) :
    Stationary {δ : X | Order.cof (Iio δ) = θ ∧ GoodAt F.seq δ} := by
  classical
  letI := WellFoundedLT.toOrderBot X
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  letI := Cardinal.noMaxOrder hr.aleph0_le
  letI : Nonempty (Point θ) := mk_ne_zero_iff.mp (by
    rw [Point,mk_ord_toType]; exact (aleph0_pos.trans_le hr.aleph0_le).ne')
  intro D hd
  obtain ⟨g,hg,hD,hb⟩ := F.sequence_in_club ha hθ hcf hd
  have hbdd : BddAbove (range g) := BddAbove.of_not_isCofinal fun h =>
    hcf.not_ge ((Order.cof_le h).trans (mk_range_le.trans (mk_ord_toType θ).le))
  let δ := sSup (range g)
  have hlt (t) : g t < δ := by
    obtain ⟨u,hu⟩ := exists_gt t
    exact (hg hu).trans_le (le_csSup hbdd (mem_range_self u))
  let e : Point θ → Iio δ := fun t => ⟨g t,hlt t⟩
  have he : StrictMono e := fun _ _ h => hg h
  have co (x) (hx : x < δ) : ∃ t, x < g t := by
    obtain ⟨_,⟨t,rfl⟩,h⟩ := (lt_csSup_iff hbdd (range_nonempty g)).mp hx
    exact ⟨t,h⟩
  have heco : IsCofinal (range e) := by
    intro x
    obtain ⟨t,ht⟩ := co x.val x.property
    exact ⟨e t,mem_range_self t,ht.le⟩
  have ht : Order.cof (Point θ) = θ := (cof_toType _).trans hr.cof_ord
  refine ⟨δ,⟨(Order.cof_congr_of_strictMono he heco).symm.trans ht,?_⟩,?_⟩
  · choose k hk using hb
    have hu : IsCofinal (⋃ i, {t | k t = i}) :=
      fun t => ⟨t,mem_iUnion.mpr ⟨k t,rfl⟩,le_rfl⟩
    obtain ⟨i,hco⟩ := isCofinal_of_isCofinal_iUnion hu (hi.trans_eq ht.symm)
    refine ⟨e '' {t | k t = i},?_,i,?_⟩
    · intro x
      obtain ⟨t,ht'⟩ := co x.val x.property
      obtain ⟨u,hu,htu⟩ := hco t
      exact ⟨e u,mem_image_of_mem _ hu,ht'.le.trans (hg.monotone htu)⟩
    · rintro _ ⟨s,_,rfl⟩ _ ⟨t,ht',rfl⟩ hst j hj
      exact hk t j ((show k t = i from ht').le.trans hj) s (he.lt_iff_lt.mp hst)
  · apply PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
    obtain ⟨a⟩ := ‹Nonempty (Point θ)›
    refine ⟨⟨_,hlt a⟩,fun x hx => ?_⟩
    obtain ⟨t,ht'⟩ := co x hx
    exact ⟨g t,hD (mem_range_self t),ht',hlt t⟩

end InfinitaryCombinatorics.PCF
