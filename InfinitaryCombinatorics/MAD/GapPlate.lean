import InfinitaryCombinatorics.MAD.TimedPlate

/-!
# Filling the gaps in a timed schedule

The next club point assigns each position to a unique small gap.
When a test has supremum outside the club, a cofinal tail of the
test belongs to a single gap. Each position thus carries just two
lists, the club list and the list from its own gap.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal

private theorem gap_index {C : Set SIndex} (club : IsClub C)
    (high : ℵ₁ < R0.splittingNumber) :
    ∃ q : SIndex → SIndex, (∀ i, #{x | q x = i} < R0.splittingNumber) ∧
      ∀ γ ∉ C, ∀ X, ShelahGuessing.CofinalIn X γ → Order.cof (Iio γ) = ℵ₁ →
        ℵ₁ ≤ #(X ∩ {x | q x = q γ} : Set SIndex) := by
  have least (x : SIndex) : ∃ y ∈ C, x ≤ y ∧ ∀ z ∈ C, x ≤ z → y ≤ z := by
    obtain ⟨z,hz,le⟩ := club.isCofinal x
    obtain ⟨y,hy,low⟩ := wellFounded_lt.has_min (C ∩ Ici x) ⟨z,hz,le⟩
    exact ⟨y,hy.1,hy.2,fun t ht h => le_of_not_gt (low t ⟨ht,h⟩)⟩
  choose q inC up low using least
  refine ⟨q,?_,?_⟩
  · intro i
    have sub : {x | q x = i} ⊆ Iic i := fun x hx => (up x).trans_eq hx
    have big : ℵ₀ ≤ #SIndex :=
      (aleph0_lt_aleph_one.trans high).le.trans_eq (mk_ord_toType _).symm
    exact (mk_le_mk_of_subset sub).trans_lt
      ((mk_Iic_lt i (by simp [SIndex]) big).trans_eq (mk_ord_toType _))
  intro γ miss X co cf
  have bound : ∃ z < γ, ∀ y ∈ C, z < y → γ ≤ y := by
    by_contra! bad
    exact miss (PcfProject.strictLimitPoints_subset_of_dirSupClosed club.dirSupClosed
      ⟨co.2.1,bad⟩)
  obtain ⟨z,lt,above⟩ := bound
  have trace : ShelahGuessing.CofinalIn (X ∩ {x | q x = q γ}) γ := by
    refine ⟨inter_subset_left.trans co.1,co.2.1,fun a ha => ?_⟩
    obtain ⟨x,hx,both,below⟩ := co.2.2 (max a z) (max_lt ha lt)
    have eq : q x = q γ := le_antisymm
      (low x _ (inC γ) (below.le.trans (up γ)))
      (low γ _ (inC x) (above _ (inC x)
        (((le_max_right _ _).trans_lt both).trans_le (up x))))
    exact ⟨x,⟨hx,eq⟩,(le_max_left _ _).trans_lt both,below⟩
  exact cf.ge.trans trace.cof_le

private theorem cofinal_test (reg : R0.splittingNumber.IsRegular)
    (high : ℵ₁ < R0.splittingNumber) {X : Set SIndex} (many : ℵ₁ ≤ #X) :
    ∃ Y ⊆ X, OT Y = (ℵ₁ : Cardinal.{0}).ord ∧
      ∃ γ, ShelahGuessing.CofinalIn Y γ ∧ Order.cof (Iio γ) = ℵ₁ := by
  let I := Point (ℵ₁ : Cardinal.{0})
  have ord : Ordinal.type ((· < ·) : I → I → Prop) ≤ OT X :=
    (Ordinal.type_toType _).trans_le ((ord_le_ord.mpr many).trans (ord_le_type _))
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp ord
  let f (i : I) := (e i).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  have ot : OT (range f) = (ℵ₁ : Cardinal.{0}).ord :=
    (mono.orderIso f).toRelIsoLT.ordinalType_congr.symm.trans (Ordinal.type_toType _)
  refine ⟨range f,range_subset_iff.mpr (fun i => (e i).property),ot,?_⟩
  have cf : Order.cof SIndex = R0.splittingNumber :=
    (Ordinal.cof_toType _).trans reg.cof_ord
  have short : ¬ IsCofinal (range f) := fun cof =>
    high.not_ge (cf.ge.trans ((Order.cof_le cof).trans (mk_range_le.trans_eq (mk_ord_toType _))))
  obtain ⟨γ,ub,least⟩ := wellFounded_lt.has_min (upperBounds (range f))
    (BddAbove.of_not_isCofinal short)
  have lub : IsLUB (range f) γ := ⟨ub,fun y hy => le_of_not_gt (least y hy)⟩
  obtain ⟨sub,acc,cof⟩ := ShelahGuessing.test_limit ot
    (aleph0_lt_aleph_one.le.trans_eq isRegular_aleph_one.cof_ord.symm) lub
  exact ⟨γ,⟨sub,acc⟩,cof.trans isRegular_aleph_one.cof_ord⟩

/-- At the least possible bounding number, the remaining local
obligations concern only sets of size strictly below the splitting
number. No uniform choice across different clubs is assumed. -/
theorem parallel_of_timedG (b : boundingNumber = ℵ₁)
    (reg : R0.splittingNumber.IsRegular) (high : ℵ₁ < R0.splittingNumber)
    (g : TimedG R0.splittingNumber)
    (localRows : ∀ W : Set SIndex, #W < R0.splittingNumber → Parallel W) :
    Parallel univ := by
  obtain ⟨C,L,club,num,shape,hit⟩ := club_rows_of_timedG reg high g
  obtain ⟨q,few,tail⟩ := gap_index club high
  choose R size row localHit using fun i => localRows _ (few i)
  refine ⟨fun i => L i ∪ R (q i) i,?_,?_,?_⟩
  · intro i _
    exact (mk_union_le _ _).trans
      ((add_le_add (num i) (size (q i) i rfl)).trans_eq (add_eq_self aleph0_lt_boundingNumber.le))
  · intro i _ Z hZ
    exact hZ.elim (shape i Z) (row (q i) i rfl Z)
  intro X _ many
  obtain ⟨Y,sub,ord,γ,co,cf⟩ := cofinal_test reg high (b.ge.trans many)
  by_cases mem : γ ∈ C
  · obtain ⟨i,lt,Z,hZ,inf⟩ := hit γ mem cf Y co ord
    obtain ⟨t,ht,above,_⟩ := co.2.2 i lt
    exact ⟨i,mem_univ i,⟨t,sub ht,above⟩,Z,Or.inl hZ,inf.mono (inter_subset_inter_right _ sub)⟩
  have large := b.le.trans (tail γ mem Y co cf)
  obtain ⟨i,hi,⟨t,ht,lt⟩,Z,hZ,inf⟩ := localHit (q γ) _ inter_subset_right large
  have eq : q i = q γ := hi
  refine ⟨i,mem_univ i,⟨t,sub ht.1,lt⟩,Z,Or.inr ?_,
    inf.mono (inter_subset_inter_right _ (inter_subset_left.trans sub))⟩
  rw [eq]
  exact hZ

theorem hasP_iff_timedG (b : boundingNumber = ℵ₁)
    (reg : R0.splittingNumber.IsRegular) (high : ℵ₁ < R0.splittingNumber)
    (localRows : ∀ W : Set SIndex, #W < R0.splittingNumber → Parallel W) :
    HasP ↔ TimedG R0.splittingNumber :=
  ⟨fun p => p.timedG b high,fun g => parallel_to_P (b.trans_lt high)
    (parallel_of_timedG b reg high g localRows)⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
