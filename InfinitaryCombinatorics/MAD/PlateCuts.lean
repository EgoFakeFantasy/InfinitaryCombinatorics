import InfinitaryCombinatorics.MAD.PlateAssembly

/-!
# Schedules on initial ordinals

At regular heights use a timed list on a club. For small cofinality
the local schedules can be overlaid at every point, so an ordinary
meeting family suffices for the unbounded tests.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal
variable {Y : Set SIndex} {μ : Cardinal.{0}}

theorem InitialOrder.chart (ord : InitialOrder Y μ) :
    ∃ e : Point μ → SIndex, StrictMono e ∧ range e = Y := by
  have eq : OT Y = μ.ord := by
    refine le_antisymm (le_of_not_gt ?_) ((ord_le_ord.mpr ord.1.ge).trans (ord_le_type _))
    intro bad
    obtain ⟨x,ex⟩ := Ordinal.typein_surj ((· < ·) : Y → Y → Prop) bad
    exact (ord.2 x.val x.property).ne ((mk_sep Y (· < x.val)).trans
      ((congrArg Ordinal.card ex).trans (card_ord _)))
  have ot : Ordinal.type ((· < ·) : Point μ → Point μ → Prop) = OT Y :=
    (Ordinal.type_toType _).trans eq.symm
  obtain ⟨f⟩ := Ordinal.type_eq.mp ot
  refine ⟨fun i => (f i).val,fun _ _ h => f.map_rel_iff.mpr h,?_⟩
  apply Subset.antisymm (range_subset_iff.mpr fun i => (f i).property)
  intro x hx
  obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem InitialOrder.parallel_of_small_cof (ord : InitialOrder Y μ)
    (b : boundingNumber = ℵ₁) (high : ℵ₁ < μ) (cf : μ.ord.cof ≤ ℵ₁)
    (meet : ShelahGuessing.H ℵ₁ μ) (small : ∀ W : Set SIndex, #W < μ → Parallel W) :
    Parallel Y := by
  have inf := (aleph0_lt_aleph_one.trans high).le
  obtain ⟨V,co,num⟩ := Order.exists_cof_eq Y
  have chart : OT Y = μ.ord := by
    obtain ⟨e,mono,rfl⟩ := ord.chart
    exact (mono.orderIso e).toRelIsoLT.ordinalType_congr.symm.trans (Ordinal.type_toType _)
  have size : #V ≤ boundingNumber := num.trans_le
    ((Ordinal.cof_type Y).symm.trans_le ((congrArg Ordinal.cof chart).trans_le (cf.trans_eq b.symm)))
  let W (i : V) := Y ∩ Iic i.val.val
  have few (i : V) : #(W i) < μ := by
    have sub : W i ⊆ insert i.val.val (Y ∩ Iio i.val.val) := by
      intro x hx
      rcases (mem_Iic.mp hx.2).eq_or_lt with eq | lt
      · exact Or.inl eq
      exact Or.inr ⟨hx.1,lt⟩
    exact ((mk_le_mk_of_subset sub).trans mk_insert_le).trans_lt
      (add_lt_of_lt inf (ord.2 _ i.val.property) (one_lt_aleph0.trans_le inf))
  obtain ⟨Q,nq,rows,hit⟩ := hitAt_of_meeting (b.trans_lt high).le meet ord.1.le
  let F := {Z ∈ Q | ∃ x ∈ Y, Z ⊆ Iio x}
  let room (Z : F) := {x ∈ Y | Z.val ⊆ Iio x}
  have space (Z : F) : #F ≤ #(room Z) := by
    apply ((mk_le_mk_of_subset (show F ⊆ Q from sep_subset _ _)).trans nq).trans
    obtain ⟨x,hx,below⟩ := Z.property.2
    have sub : Y ⊆ (Y ∩ Iio x) ∪ room Z := by
      intro y hy
      rcases lt_or_ge y x with l | l
      · exact Or.inl ⟨hy,l⟩
      exact Or.inr ⟨hy,below.trans (Iio_subset_Iio l)⟩
    by_contra! bad
    exact ord.1.not_lt (((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt inf (ord.2 x hx) bad))
  obtain ⟨seat,inj,place⟩ := distinct_representatives room space
  refine assemble_plate b W (fun _ => inter_subset_left)
    (fun _ => (mk_subtype_le _).trans size) (fun i => small _ (few i))
    seat inj (fun Z => {Z.val}) ?_ ?_ ?_
  · intro Z
    exact (mk_singleton _).trans_le (one_lt_aleph0.trans aleph0_lt_boundingNumber).le
  · intro Z T hT
    rw [mem_singleton_iff.mp hT]
    exact ⟨(place Z).2,(rows _ Z.property.1).2⟩
  intro X sub ot dispersed
  have card : #X = ℵ₁ := (congrArg Ordinal.card ot).trans (card_ord _)
  obtain ⟨Z,hZ,many⟩ := hit _ sub card.ge
  obtain ⟨x,hx,bound⟩ := row_below_test ot (rows Z hZ).2 many
  let m : F := ⟨Z,hZ,x,sub hx,bound⟩
  refine ⟨m,(place m).1,?_,Z,mem_singleton _,many⟩
  obtain ⟨i,hi,le⟩ := co ⟨seat m,(place m).1⟩
  by_contra! bad
  have incl : X ⊆ X ∩ W ⟨i,hi⟩ :=
    fun t ht => ⟨ht,sub ht,(bad t ht).trans (show seat m ≤ i.val from le)⟩
  exact card.not_lt ((mk_le_mk_of_subset incl).trans_lt ((dispersed _).trans_eq b))

private def clubGap (C : Set (Point μ)) (i : C) :=
  {x : Point μ | x < i.val ∧ ∀ y ∈ C, x < y → i.val ≤ y}

/-- Dispersal over the gaps forces the actual supremum onto the club. -/
private theorem dispersed_cut (reg : μ.IsRegular) (high : ℵ₁ < μ)
    {C : Set (Point μ)} (club : IsClub C) {A : Set (Point μ)}
    (ot : Ordinal.type ((· < ·) : A → A → Prop) = (ℵ₁ : Cardinal.{0}).ord)
    (few : ∀ i : C, #(A ∩ clubGap C i : Set (Point μ)) < ℵ₁) :
    ∃ γ ∈ C, Order.cof (Iio γ) = ℵ₁ ∧ ShelahGuessing.CofinalIn A γ := by
  have cf : Order.cof (Point μ) = μ := (Ordinal.cof_toType _).trans reg.cof_ord
  have card : #A = ℵ₁ := (congrArg Ordinal.card ot).trans (card_ord _)
  have short : ¬ IsCofinal A := fun h =>
    high.not_ge (cf.ge.trans ((Order.cof_le h).trans_eq card))
  obtain ⟨γ,ub,least⟩ := wellFounded_lt.has_min (upperBounds A)
    (BddAbove.of_not_isCofinal short)
  have lub : IsLUB A γ := ⟨ub,fun y hy => le_of_not_gt (least y hy)⟩
  obtain ⟨sub,acc,cof⟩ := ShelahGuessing.test_limit ot
    (aleph0_lt_aleph_one.le.trans_eq isRegular_aleph_one.cof_ord.symm) lub
  refine ⟨γ,?_,cof.trans isRegular_aleph_one.cof_ord,sub,acc⟩
  by_contra miss
  have bound : ∃ z < γ, ∀ y ∈ C, z < y → γ ≤ y := by
    by_contra! bad
    exact miss (PcfProject.strictLimitPoints_subset_of_dirSupClosed club.dirSupClosed
      ⟨acc.1,bad⟩)
  obtain ⟨z,lt,above⟩ := bound
  obtain ⟨v,hv,le⟩ := club.isCofinal γ
  obtain ⟨i,hi,first⟩ := wellFounded_lt.has_min (C ∩ Ici γ) ⟨v,hv,le⟩
  have cover : A ⊆ (A ∩ Iio z) ∪ (A ∩ clubGap C ⟨i,hi.1⟩) := by
    intro x hx
    rcases lt_or_ge x z with l | l
    · exact Or.inl ⟨hx,l⟩
    exact Or.inr ⟨hx,(mem_Iio.mp (sub hx)).trans_le hi.2,
      fun y hy lt' => le_of_not_gt (first y ⟨hy,above y hy (l.trans_lt lt')⟩)⟩
  exact card.not_lt (((mk_le_mk_of_subset cover).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt aleph0_lt_aleph_one.le (ShelahGuessing.size_cut ot lub lt) (few _)))

theorem InitialOrder.parallel_of_timed (ord : InitialOrder Y μ)
    (b : boundingNumber = ℵ₁) (reg : μ.IsRegular) (high : ℵ₁ < μ)
    (g : TimedG μ) (small : ∀ W : Set SIndex, #W < μ → Parallel W) :
    Parallel Y := by
  obtain ⟨e,mono,eq⟩ := ord.chart
  have inY (i) : e i ∈ Y := by rw [← eq]; exact mem_range_self i
  obtain ⟨D,C,size,club,hit⟩ := g
  have cf : Order.cof (Point μ) = μ := (Ordinal.cof_toType _).trans reg.cof_ord
  have hu := aleph0_lt_aleph_one.trans high
  have short (i) : ¬ IsCofinal (D i) := fun h =>
    hu.not_ge (cf.ge.trans ((Order.cof_le h).trans_eq (size i)))
  choose cut below using fun i => not_isCofinal_iff.mp (short i)
  have room (i) : #(Point μ) ≤ #(Ici (cut i)) := by
    have co : IsCofinal (Ici (cut i)) := fun x =>
      ⟨max (cut i) x,mem_Ici.mpr (le_max_left (cut i) x),le_max_right (cut i) x⟩
    exact (mk_ord_toType _).trans_le (cf.ge.trans (Order.cof_le co))
  obtain ⟨seat,inj,above⟩ := distinct_representatives (fun i => Ici (cut i)) room
  obtain ⟨B,hB,close⟩ := ShelahGuessing.closure_club reg hu (fun i => {seat i})
    (fun _ => (mk_singleton _).trans_lt (one_lt_aleph0.trans hu))
  let E := C ∩ B
  have hE : IsClub E := club.inter (hu.trans_eq cf.symm).ne' hB
  let W (i : E) := e '' clubGap E i
  have smallW (i : E) : #(W i) < μ := mk_image_le.trans_lt
    ((mk_le_mk_of_subset (show clubGap E i ⊆ Iio i.val from fun _ h => h.1)).trans_lt
      (ShelahGuessing.size_below i.val))
  have uniq (i j : E) (x : SIndex) (hi : x ∈ W i) (hj : x ∈ W j) : i = j := by
    obtain ⟨u,hu,rfl⟩ := hi
    obtain ⟨v,hv,ev⟩ := hj
    obtain rfl := mono.injective ev
    exact Subtype.ext (le_antisymm (hu.2 _ j.property hv.1) (hv.2 _ i.property hu.1))
  choose Q num row dense using fun i => countable_hit
    (le_aleph0_iff_set_countable.mp (show #(e '' D i) ≤ ℵ₀ from mk_image_le.trans_eq (size i)))
  refine assemble_plate b W (fun i => image_subset_iff.mpr fun x _ => inY x)
    (few_blocks uniq) (fun i => small _ (smallW i)) (e ∘ seat)
    (mono.injective.comp inj) Q num ?_ ?_
  · intro m Z hZ
    refine ⟨?_,(row m Z hZ).2⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (row m Z hZ).1 hy
    exact mono ((below m x hx).trans_le (above m))
  intro X inc ot dispersed
  let A := e ⁻¹' X
  have imageA : e '' A = X := image_preimage_eq_of_subset (by rw [eq]; exact inc)
  have typeA : Ordinal.type ((· < ·) : A → A → Prop) = (ℵ₁ : Cardinal.{0}).ord := by
    apply (StrictMonoOn.orderIso e A (mono.strictMonoOn A)).toRelIsoLT.ordinalType_congr.trans
    change OT (e '' A) = _
    rwa [imageA]
  have bound (i : E) : #(A ∩ clubGap E i : Set (Point μ)) < ℵ₁ := by
    have sub : e '' (A ∩ clubGap E i) ⊆ X ∩ W i := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨hx.1,mem_image_of_mem e hx.2⟩
    exact (mk_image_eq mono.injective).symm.trans_lt
      ((mk_le_mk_of_subset sub).trans_lt ((dispersed i).trans_eq b))
  obtain ⟨γ,hγ,cof,co⟩ := dispersed_cut reg high hE typeA bound
  obtain ⟨m,lt,many⟩ := hit γ hγ.1 cof A co typeA
  obtain ⟨t,ht,gt,_⟩ := co.2.2 _ (close γ hγ.2 m lt (mem_singleton _))
  have many' : (e '' (D m ∩ A)).Infinite :=
    (aleph0_le_mk_set.mp many.ge).image mono.injective.injOn
  obtain ⟨Z,hZ,inf⟩ := dense m _ (image_mono inter_subset_left) many'
  refine ⟨m,inY _,⟨e t,ht,mono gt⟩,Z,hZ,inf.mono (inter_subset_inter_right _ ?_)⟩
  rintro _ ⟨_,hx,rfl⟩
  exact hx.2

end InfinitaryCombinatorics.MADTheory.ShelahPlate
