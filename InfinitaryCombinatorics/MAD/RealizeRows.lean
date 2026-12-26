import InfinitaryCombinatorics.MAD.ParallelRows

/-!
# Converting the parallel schedule to P(𝔟,𝔰)

Individual test placements are short. For order type 𝔟,
passing a set of fewer than 𝔟 further indices cannot exhaust a
nonempty final segment. This permits one actual row per index
strictly below the required supremum.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

private theorem longer {Y : Set SIndex} (h : OT Y = boundingNumber.ord)
    {i j : SIndex} (u : ∃ t ∈ Y, i < t) (l : #(Icc i j) < boundingNumber) :
    ∃ t ∈ Y, j < t := by
  by_contra! bad
  obtain ⟨t,m,v⟩ := u
  let a : Y := ⟨t,m⟩
  have w : #(Iio a) < boundingNumber := lt_ord.mp
    ((Ordinal.typein_lt_type ((· < ·) : Y → Y → Prop) a).trans_eq h)
  have d : Y ⊆ Subtype.val '' (Iio a) ∪ Icc i j := by
    intro x r
    rcases lt_or_ge x t with e | e
    · exact Or.inl ⟨⟨x,r⟩,e,rfl⟩
    exact Or.inr ⟨v.le.trans e,bad x r⟩
  have y : #Y = boundingNumber := (congrArg Ordinal.card h).trans (card_ord _)
  exact y.not_lt (((mk_le_mk_of_subset d).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le (mk_image_le.trans_lt w) l))

private theorem default_masks : ∃ V : SIndex → Set SIndex,
    (∀ i, V i ⊆ Iio i) ∧ ∀ i, (Iio i).Infinite → OT (V i) = ω := by
  have h (i : SIndex) : ∃ Z, Z ⊆ Iio i ∧ ((Iio i).Infinite → OT Z = ω) := by
    by_cases e : (Iio i).Infinite
    · obtain ⟨g,m,u⟩ := increasing_sample e
      have mono : StrictMono (fun j => (⟨g j,mem_range_self j⟩ : range g)) := fun _ _ l => m l
      have sur : Function.Surjective (fun j => (⟨g j,mem_range_self j⟩ : range g)) := by
        rintro ⟨_,j,rfl⟩
        exact ⟨j,rfl⟩
      exact ⟨range g,u,fun _ => (mono.orderIsoOfSurjective _ sur).toRelIsoLT.ordinalType_congr.symm.trans
        Ordinal.type_nat_lt⟩
    exact ⟨∅,empty_subset _,fun v => (e v).elim⟩
  choose V m t using h
  exact ⟨V,m,t⟩

theorem parallel_to_P (b : boundingNumber < R0.splittingNumber)
    (q : Parallel Set.univ) : HasP := by
  classical
  obtain ⟨L,c,w,h⟩ := q
  obtain ⟨P⟩ := exists_placement b
  have e (i) : Nonempty (L i ↪ BIndex) :=
    (c i (mem_univ i)).trans_eq (mk_ord_toType _).symm
  let r i := Classical.choice (e i)
  let place (x : Σ i, L i) := P.seat (x.1,some (r x.1 x.2))
  have inj : Function.Injective place := by
    rintro ⟨i,u⟩ ⟨j,v⟩ z
    have f : (i,some (r i u)) = (j,some (r j v)) := P.seat.injective z
    have l : i = j := congrArg Prod.fst f
    subst j
    have m := (r i).injective (Option.some.inj (congrArg Prod.snd f))
    rw [m]
  obtain ⟨V,s,t⟩ := default_masks
  let R := fun i => if l : i ∈ range place then l.choose.2.val else V i
  have eq (x) : R (place x) = x.2.val := by
    have a : place x ∈ range place := mem_range_self _
    unfold R
    rw [dif_pos a,inj a.choose_spec]
  refine ⟨R,?_,?_,?_⟩
  · intro i
    by_cases e : i ∈ range place
    · obtain ⟨x,rfl⟩ := e
      rw [eq]
      exact (w _ (mem_univ x.1) _ x.2.property).1.trans
        (Iio_subset_Iio (P.later (x.1,some (r x.1 x.2))).le)
    simpa only [R,dif_neg e] using s i
  · intro i l
    by_cases e : i ∈ range place
    · obtain ⟨x,rfl⟩ := e
      rw [eq]
      exact (w _ (mem_univ x.1) _ x.2.property).2
    simpa only [R,dif_neg e] using t i l
  intro Y y
  have m : #Y = boundingNumber := (congrArg Ordinal.card y).trans (card_ord _)
  obtain ⟨i,_,u,Z,z,d⟩ := h Y (subset_univ _) m.ge
  exact ⟨place ⟨i,⟨Z,z⟩⟩,longer y u (P.short (i,some (r i ⟨Z,z⟩))),by rw [eq]; exact d⟩

theorem meeting_below_aleph_omega (b : boundingNumber < R0.splittingNumber)
    (l : R0.splittingNumber < ℵ_ ω) : HasP := by
  obtain ⟨o,e⟩ := mem_range_aleph_iff.mpr (aleph0_lt_boundingNumber.trans b).le
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp (e.trans_lt l))
  apply parallel_to_P b
  apply finite_parallel n (b.le.trans_eq e.symm)
  refine ⟨by rw [mk_univ,mk_ord_toType,e],?_⟩
  intro i _
  rw [univ_inter,e]
  exact lt_ord.mp (Ordinal.typein_lt_self i)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
