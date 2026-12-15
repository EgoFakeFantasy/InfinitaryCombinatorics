import InfinitaryCombinatorics.PCF.ClubRepresentation

/-!
# Continuous response sequences and the club representation theorem

Build cardinal sequences continuously while exceeding a prescription at
every successor. The prescription may inspect the whole current prefix.
We first use this for Abraham–Magidor 2.23 and Exercise 4.17 with no
prescribed sequence; the same recursion accommodates ladder bounds.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L κ τ μ : Cardinal.{u}}

/-- At every later stage the sequence exceeds the response to the
current prefix. The bound on the length allows equality with cf L. -/
theorem continuous_responses (hL : Order.IsSuccLimit L)
    (hk : κ ≤ L.ord.cof) (ht : τ < L)
    (R : ∀ i : Point κ, (Iic i → Cardinal.{u}) → Cardinal.{u})
    (hb : ∀ i u, (∀ x, u x < L) → R i u < L) :
    ∃ c : Point κ → Cardinal.{u}, StrictMono c ∧ (∀ i, τ ≤ c i ∧ c i < L) ∧
      (∀ i j, i < j → R i (fun x => c x.val) < c j) ∧
      ∀ j ∈ StrictLimitPoints (univ : Set (Point κ)), c j = ⨆ i : Iio j, c i.val := by
  let body (j : Point κ) (v : ∀ i, i < j → Cardinal.{u}) :=
    max τ (⨆ i : Iio j, Order.succ (max (v i.val i.property)
      (R i.val (fun x => v x.val (x.property.trans_lt i.property)))))
  let c := WellFounded.fix (C := fun _ => Cardinal.{u}) wellFounded_lt body
  let f (i : Point κ) := Order.succ (max (c i) (R i (fun x => c x.val)))
  have eq (j : Point κ) : c j = max τ (⨆ i : Iio j, f i.val) :=
    WellFounded.fix_eq (C := fun _ => Cardinal.{u}) wellFounded_lt body j
  have high (i) : τ ≤ c i := (le_max_left _ _).trans_eq (eq i).symm
  have step (i j) (h : i < j) : f i ≤ c j := by
    rw [eq j]
    exact (le_ciSup (f := fun x : Iio j => f x.val) Cardinal.bddAbove_of_small ⟨i,h⟩).trans
      (le_max_right _ _)
  have inc : StrictMono c := fun {i j} h =>
    (Order.lt_succ_of_le (le_max_left _ _)).trans_le (step i j h)
  refine ⟨c,inc,fun i => ⟨high i,?_⟩,
    fun i j h => (Order.lt_succ_of_le (le_max_right _ _)).trans_le (step i j h),?_⟩
  · induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [eq i]
      refine max_lt ht (iSup_lt_of_lt_cof_ord ((initial_small i).trans_le hk) ?_)
      intro x
      exact hL.succ_lt (max_lt (ih _ x.property)
        (hb _ _ (fun y => ih _ (y.property.trans_lt x.property))))
  intro j hj
  refine le_antisymm ?_ (ciSup_le' (fun x => (inc x.property).le))
  rw [eq j]
  have hupper (i : Iio j) : c i.val ≤ ⨆ y : Iio j, c y.val :=
    le_ciSup (f := fun y : Iio j => c y.val) Cardinal.bddAbove_of_small i
  obtain ⟨k,hk'⟩ := hj.1
  refine max_le ((high k).trans (hupper ⟨k,hk'⟩)) (ciSup_le' ?_)
  intro i
  obtain ⟨z,_,hz,hz'⟩ := hj.2 i.val i.property
  exact (step _ _ hz).trans (hupper ⟨z,hz'⟩)

/-- Record the image as a club in the initial ordinal itself, not
merely as a cofinal family indexed by a club in the cofinality. -/
theorem cardinal_club_image (hk : κ.IsRegular) {c : Point κ → Cardinal.{u}}
    (hs : StrictMono c) (hb : ∀ i, c i < μ)
    (hu : ∀ ρ < μ, ∃ i, ρ < c i)
    (hc : ∀ j ∈ StrictLimitPoints (univ : Set (Point κ)), c j = ⨆ i : Iio j, c i.val)
    {C : Set (Point κ)} (hC : IsClub C) :
    IsClub ((fun i => (Ordinal.ToType.mk ⟨(c i).ord,ord_lt_ord.mpr (hb i)⟩ : Point μ)) '' C) := by
  letI := point_nonempty hk
  let f (i) : Point μ := Ordinal.ToType.mk ⟨(c i).ord,ord_lt_ord.mpr (hb i)⟩
  have hn : Order.IsNormal c := by
    refine ⟨hs,?_⟩
    intro j hj z hz
    have he : j ∈ StrictLimitPoints (univ : Set (Point κ)) := by
      refine ⟨not_isMin_iff.mp hj.not_isMin,?_⟩
      intro i hi
      obtain ⟨t,hit,ht⟩ := hj.lt_iff_exists_lt.mp hi
      exact ⟨t,mem_univ _,hit,ht⟩
    rw [hc j he]
    exact ciSup_le' fun i => hz (mem_image_of_mem _ i.property)
  have hf : Order.IsNormal f := by
    refine ⟨fun i j h => Ordinal.ToType.mk.strictMono (ord_lt_ord.mpr (hs h)),?_⟩
    intro j hj z hz
    apply (Ordinal.ToType.mk.symm.le_iff_le).mp
    simp only [f,OrderIso.symm_apply_apply]
    apply (isNormal_ord.comp hn).mem_lowerBounds_upperBounds_of_isSuccLimit hj
    rintro _ ⟨i,hi,rfl⟩
    have h := Ordinal.ToType.mk.symm.monotone (hz (mem_image_of_mem f hi))
    simpa only [f,OrderIso.symm_apply_apply,Function.comp_apply] using! h
  apply isClub_image_of_isNormal_of_isCofinal hf _ hC
  intro z
  obtain ⟨i,hi⟩ := hu _ (lt_ord.mp (show (Ordinal.ToType.mk.symm z).val < μ.ord from (Ordinal.ToType.mk.symm z).property))
  refine ⟨f i,mem_range_self i,?_⟩
  apply (Ordinal.ToType.mk.symm.le_iff_le).mp
  simp only [f,OrderIso.symm_apply_apply]
  exact (lt_ord.mpr hi).le

/-- A continuous cofinal sequence whose successor factors on a club
give the exact maximum and both scale presentations. The corresponding
set of cardinals is itself club in μ (viewed as an initial ordinal). -/
theorem singular_club_representation (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    ∃ c : Point μ.ord.cof → Cardinal.{u}, ∃ hb : ∀ i, c i < μ, StrictMono c ∧
      (∀ i, μ.ord.cof ≤ c i) ∧ (∀ ρ < μ, ∃ i, ρ < c i) ∧
      (∀ j ∈ StrictLimitPoints (univ : Set (Point μ.ord.cof)), c j = ⨆ i : Iio j, c i.val) ∧
      ∃ C : Set (Point μ.ord.cof), IsClub C ∧
        IsClub ((fun i => (Ordinal.ToType.mk ⟨(c i).ord,ord_lt_ord.mpr (hb i)⟩ : Point μ)) '' C) ∧
        let a (i : C) := Order.succ (c i.val)
        IsGreatest {ν | Possible a ν} (Order.succ μ) ∧
        HasTrueCofinality (frame a (belowIdeal a μ)) (length (Order.succ μ)) ∧
        Nonempty (TailScale a (Point (Order.succ μ))) := by
  obtain ⟨S,a,hs,ha,_⟩ := singular_factors hm
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType μ.ord.cof).trans hs.symm)
  have hk := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨c,hc,hr,step,hcont⟩ := continuous_responses hm.isSuccLimit le_rfl
    hm.cof_ord_lt (fun i _ => a (e i)) (fun i _ _ => ha.below _)
  have ht (ρ) (hρ : ρ < μ) : ∃ i, ρ < c i := by
    obtain ⟨x,hx⟩ := ha.tend _ hρ
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,hj⟩ := exists_gt i
    exact ⟨j,(hx _ le_rfl).trans (step i j hj)⟩
  have hf : Factors (fun i => Order.succ (c i)) μ := by
    refine ⟨fun i => isRegular_succ (hu.le.trans (hr i).1),
      fun i => hm.isSuccLimit.succ_lt (hr i).2,?_⟩
    intro ρ hρ
    obtain ⟨i,hi⟩ := ht _ hρ
    exact ⟨i,fun j hij => Order.lt_succ_of_le (hi.le.trans (hc.monotone hij))⟩
  obtain ⟨C,hC,hout⟩ := club_representation hm hk hu (fun i => (hr i).1) hf
    (fun j hj => (hcont j hj).le)
  exact ⟨c,fun i => (hr i).2,hc,fun i => (hr i).1,ht,hcont,C,hC,
    cardinal_club_image hk hc (fun i => (hr i).2) ht hcont hC,hout⟩

end InfinitaryCombinatorics.PCF
