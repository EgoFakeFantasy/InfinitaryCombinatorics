import InfinitaryCombinatorics.Principles.ClubGuessing

/-!
# Enumerating clubs below a point

A row uses the initial ordinal of the prescribed cardinal. Restricting
its indices to a club and re-enumerating keeps both its order type and
its closed range. These operations take place in the original carrier.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

/-- A strictly increasing enumeration with closed, cofinal range below δ. -/
structure ClubEnumeration (δ : X) (f : K → X) : Prop where
  strict : StrictMono f
  club : ClubBelow (range f) δ

namespace ClubEnumeration
variable {f : K → X}

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem below (h : ClubEnumeration δ f) (i : K) : f i < δ :=
  h.club.1 (mem_range_self _)

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem above (h : ClubEnumeration δ f) (x) (hx : x < δ) : ∃ i, x < f i := by
  obtain ⟨_,⟨i,rfl⟩,l,_⟩ := h.club.2.1.2 x hx
  exact ⟨i,l⟩

theorem order_type {g : Point κ → X} (h : ClubEnumeration δ g) :
    typeLT (range g) = κ.ord := by
  have he : typeLT (Point κ) = typeLT (range g) := by
    refine type_eq.mpr ⟨⟨Equiv.ofInjective g h.strict.injective,?_⟩⟩
    exact h.strict.lt_iff_lt
  exact he.symm.trans (type_toType _)

/-- Read a subset of order type κ as an actual increasing function. -/
theorem enumerate {C : Set X} (ht : typeLT C = κ.ord) :
    ∃ g : Point κ → X, StrictMono g ∧ range g = C := by
  obtain ⟨e⟩ := type_eq.mp ((type_toType _).trans ht.symm)
  refine ⟨fun i => (e i).val,fun _ _ hij => e.map_rel_iff.mpr hij,?_⟩
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,fun hx =>
    ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

theorem of_cofinality (hk : ℵ₀ ≤ κ) (hδ : δ ∈ CofinalityPoints X κ) :
    ∃ g : Point κ → X, ClubEnumeration δ g := by
  have lim : δ ∈ PcfProject.StrictLimitPoints (Iio δ) := by
    refine ⟨hδ.1.1,fun x hx => ?_⟩
    obtain ⟨y,_,l,k⟩ := hδ.1.2 x hx
    exact ⟨y,k,l,k⟩
  obtain ⟨C,hC,ht,_⟩ := thin_club_guess hk hδ.2 Subset.rfl lim
  obtain ⟨g,hg,he⟩ := enumerate ht
  exact ⟨g,hg,he.symm ▸ hC⟩

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem image (h : ClubEnumeration δ f) {D : Set K} (hd : IsClub D) :
    ClubBelow (f '' D) δ := by
  refine ⟨image_subset_range _ _ |>.trans h.club.1,⟨h.club.2.1.1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := h.above x hx
    obtain ⟨j,hj,l⟩ := hd.isCofinal i
    exact ⟨f j,⟨j,hj,rfl⟩,hi.trans_le (h.strict.monotone l),h.below _⟩
  · intro x hx lim
    obtain ⟨i,rfl⟩ := h.club.2.2 x hx
      (PcfProject.strictLimitPoints_mono (image_subset_range _ _) lim)
    refine ⟨i,PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed ?_,rfl⟩
    constructor
    · obtain ⟨b,hb⟩ := lim.1
      obtain ⟨_,⟨j,_,rfl⟩,_,l⟩ := lim.2 b hb
      exact ⟨j,h.strict.lt_iff_lt.mp l⟩
    · intro b hb
      obtain ⟨_,⟨j,hj,rfl⟩,l,k⟩ := lim.2 _ (h.strict hb)
      exact ⟨j,hj,h.strict.lt_iff_lt.mp l,h.strict.lt_iff_lt.mp k⟩

omit [WellFoundedLT X] in
/-- Re-index after deleting a nonstationary set of indices. -/
theorem thin (hk : κ.IsRegular) {g : Point κ → X} (h : ClubEnumeration δ g)
    {D : Set (Point κ)} (hd : IsClub D) :
    ∃ r : Point κ → X, ClubEnumeration δ r ∧ range r = g '' D := by
  have co : Order.cof (Point κ) = κ := (cof_toType _).trans hk.cof_ord
  have ht : typeLT D = κ.ord :=
    le_antisymm ((type_set_le D).trans_eq (type_toType _))
      (ord_le.mpr (co.ge.trans (Order.cof_le hd.isCofinal)))
  obtain ⟨v,hv,he⟩ := enumerate ht
  have hr : range (g ∘ v) = g '' D := by rw [range_comp,he]
  exact ⟨g ∘ v,⟨h.strict.comp hv,hr.symm ▸ h.image hd⟩,hr⟩

end ClubEnumeration
end InfinitaryCombinatorics
