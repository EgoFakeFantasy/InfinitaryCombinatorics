import InfinitaryCombinatorics.Principles.Square

/-! Thinness at accumulation points extends to every cut. A bounded cut is
an earlier cut, possibly with its endpoint added. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] {κ : Cardinal.{u}}

def ClubCuts (C : X → Set X) (x : X) : Set (Set X) :=
  {a | ∃ z ∈ PcfProject.StrictLimitPoints (univ : Set X), x ≤ z ∧ a = C z ∩ Iio x}

theorem cuts_tree {C : X → Set X} (h : IsCofinal (PcfProject.StrictLimitPoints (univ : Set X))) :
    BinaryTree (ClubCuts C) := by
  refine ⟨fun x => ?_,?_,?_⟩
  · obtain ⟨z,hz,hxz⟩ := h x
    exact ⟨_,z,hz,hxz,rfl⟩
  · rintro x _ ⟨z,_,_,rfl⟩
    exact inter_subset_right
  · rintro x y hxy _ ⟨z,hz,hyz,rfl⟩
    exact ⟨z,hz,hxy.trans hyz,by rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio hxy)]⟩

private theorem split_cut (C : X → Set X) (x : X) :
    ClubCuts C x ⊆ insert ∅ (SquareTraces C x ∪ ⋃ y : Iio x,
      (ClubCuts C y.val ∪ (insert y.val '' ClubCuts C y.val))) := by
  rintro _ ⟨z,hz,hxz,rfl⟩
  by_cases h : (C z ∩ Iio x).Nonempty
  · right
    by_cases ha : x ∈ PcfProject.StrictLimitPoints (C z)
    · exact Or.inl ⟨z,hz,hxz,ha,rfl⟩
    right
    obtain ⟨a,_,ha'⟩ := h
    have hn : ¬ ∀ y < x, ∃ t ∈ C z, y < t ∧ t < x := fun h => ha ⟨⟨a,ha'⟩,h⟩
    push Not at hn
    obtain ⟨y,hy,hb⟩ := hn
    have hle (t) (ht : t ∈ C z ∩ Iio x) : t ≤ y :=
      le_of_not_gt fun he => (hb t ht.1 he).not_gt ht.2
    have hm : C z ∩ Iio y ∈ ClubCuts C y := ⟨z,hz,hy.le.trans hxz,rfl⟩
    refine mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩
    by_cases he : y ∈ C z
    · right
      refine ⟨_,hm,Subset.antisymm ?_ ?_⟩
      · rintro t (rfl | ht)
        · exact ⟨he,hy⟩
        · exact ⟨ht.1,lt_trans ht.2 hy⟩
      · intro t ht
        exact (hle t ht).eq_or_lt.imp_right fun hl => ⟨ht.1,hl⟩
    · left
      have eq : C z ∩ Iio x = C z ∩ Iio y := by
        refine Subset.antisymm ?_ (fun _ ht => ⟨ht.1,lt_trans ht.2 hy⟩)
        intro t ht
        exact ⟨ht.1,(hle t ht).lt_of_ne (fun hty => he (hty ▸ ht.1))⟩
      exact eq.symm ▸ hm
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

theorem cuts_thin [WellFoundedLT X] (hk : ℵ₀ ≤ κ) (hi : ∀ x : X, #(Iio x) ≤ κ)
    {C : X → Set X} (hw : ∀ x ∈ PcfProject.StrictLimitPoints univ, #(SquareTraces C x) ≤ κ)
    (x : X) : #(ClubCuts C x) ≤ κ := by
  have union_bound {A B : Set (Set X)} (ha : #A ≤ κ) (hb : #B ≤ κ) : #(A ∪ B : Set (Set X)) ≤ κ :=
    (mk_union_le _ _).trans ((add_le_add ha hb).trans (Cardinal.add_eq_self hk).le)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have ht : #(SquareTraces C x) ≤ κ := by
      by_cases h : x ∈ PcfProject.StrictLimitPoints univ
      · exact hw x h
      · have he : SquareTraces C x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro _ ⟨z,_,_,ha,_⟩
          exact h (PcfProject.strictLimitPoints_mono (subset_univ _) ha)
        simp [he]
    refine (mk_le_mk_of_subset (split_cut C x)).trans (mk_insert_le.trans ?_)
    refine (add_le_add (union_bound ht ?_) le_rfl).trans (Cardinal.add_one_eq hk).le
    refine (mk_iUnion_le _).trans ((mul_le_mul' (hi x) ?_).trans (Cardinal.mul_eq_self hk).le)
    apply ciSup_le'
    intro y
    exact union_bound (ih y.val y.property) (mk_image_le.trans (ih y.val y.property))

theorem weakSquare_iff_cuts (hk : ℵ₀ ≤ κ) :
    WeakSquare κ ↔ ∃ C : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType,
      (∀ x ∈ PcfProject.StrictLimitPoints univ, ClubBelow (C x) x ∧ typeLT (C x) ≤ κ.ord) ∧
        BinaryTree (ClubCuts C) ∧ ∀ x, #(ClubCuts C x) ≤ κ := by
  rw [weakSquare_iff_traces]
  constructor
  · rintro ⟨C,hC⟩
    letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
    letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
      rw [mk_ord_toType]; exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
    have hcf : κ < Order.cof (Order.succ κ).ord.ToType := by
      rw [← Ordinal.cof_type,type_toType,(isRegular_succ hk).cof_ord]
      exact Order.lt_succ _
    refine ⟨C,fun x hx => ⟨(hC x hx).1,(hC x hx).2.1⟩,
      cuts_tree (PcfProject.strictLimitPoints_isCofinal (hk.trans_lt hcf).ne'
        (fun x => ⟨x,mem_univ _,le_rfl⟩)),cuts_thin hk ?_ (fun x hx => (hC x hx).2.2)⟩
    intro x
    exact Order.lt_succ_iff.mp ((mk_Iio_lt x (by rw [mk_ord_toType,type_toType])).trans_eq
      (mk_ord_toType (Order.succ κ)))
  · rintro ⟨C,hC,_,hw⟩
    refine ⟨C,fun x hx => ⟨(hC x hx).1,(hC x hx).2,(mk_le_mk_of_subset ?_).trans (hw x)⟩⟩
    rintro _ ⟨z,hz,hxz,_,he⟩
    exact ⟨z,hz,hxz,he⟩

end InfinitaryCombinatorics
