import InfinitaryCombinatorics.PCF.ClubGuess
import InfinitaryCombinatorics.Principles.Coherence

/-! Shelah club guessing with a gap of more than one cardinal.
First thin the raw guesses to minimal order type. Close each guess
inside its limit point. Every closed target containing the raw guess
still contains the resulting club. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ τ : Cardinal.{u}}

theorem thin_club_guess {δ : X} (hk : ℵ₀ ≤ κ) (he : Order.cof (Iio δ) = κ)
    {H : Set X} (hs : H ⊆ Iio δ) (hl : δ ∈ PcfProject.StrictLimitPoints H) :
    ∃ C, ClubBelow C δ ∧ typeLT C = κ.ord ∧ ∀ E, IsClub E → H ⊆ E → C ⊆ E := by
  classical
  let v : H → Iio δ := fun x => ⟨x.val,hs x.property⟩
  have hv : StrictMono v := fun _ _ h => h
  have hco : IsCofinal (range v) := by
    intro x
    obtain ⟨y,hy,l,_⟩ := hl.2 _ x.property
    exact ⟨v ⟨y,hy⟩,mem_range_self _,l.le⟩
  obtain ⟨A,hA,hord⟩ := exists_ord_cof_eq H
  rw [Order.cof_congr_of_strictMono hv hco,he] at hord
  let g : A → X := fun i => i.val.val
  have hg : StrictMono g := fun _ _ h => h
  have hit (x) (hx : x < δ) : ∃ i, x < g i := by
    obtain ⟨y,hy,l,_⟩ := hl.2 _ hx
    obtain ⟨z,hz,h⟩ := hA ⟨y,hy⟩
    exact ⟨⟨z,hz⟩,l.trans_le h⟩
  let D := range g
  let C := D ∪ (PcfProject.StrictLimitPoints D ∩ Iio δ)
  have sub : D ⊆ H := range_subset_iff.mpr fun i => i.val.property
  have hc : ClubBelow C δ := by
    refine ⟨union_subset (sub.trans hs) inter_subset_right,⟨hl.1,?_⟩,?_⟩
    · intro y hy
      obtain ⟨i,l⟩ := hit y hy
      exact ⟨g i,Or.inl (mem_range_self _),l,hs (sub (mem_range_self _))⟩
    · intro y hy ha
      refine Or.inr ⟨⟨ha.1,fun z hz => ?_⟩,hy⟩
      obtain ⟨w,hw,l,k⟩ := ha.2 z hz
      rcases hw with hm|hm
      · exact ⟨w,hm,l,k⟩
      · obtain ⟨u,hu,hzu,huw⟩ := hm.1.2 z l
        exact ⟨u,hu,hzu,huw.trans k⟩
  refine ⟨C,hc,le_antisymm ?_ ?_,?_⟩
  · by_contra! h
    obtain ⟨z,hz⟩ := typein_surj _ h
    have big : #(Iio z) = κ := (congrArg Ordinal.card hz).trans (card_ord _)
    obtain ⟨i,hi⟩ := hit z.val (hc.1 z.property)
    have small : #(Iio i) < κ := lt_ord.mp ((typein_lt_type LT.lt i).trans_eq hord)
    let B := PcfProject.StrictLimitPoints D ∩ Iio z.val
    have pick (b : B) : ∃ j : Iio i, b.val ≤ g j.val ∧ ∀ t, b.val ≤ g t → j.val ≤ t := by
      have below : b.val < δ := lt_trans b.property.2 (hc.1 z.property)
      obtain ⟨t,ht⟩ := hit b.val below
      obtain ⟨j,hj,hmin⟩ := wellFounded_lt.has_min {r | b.val ≤ g r} ⟨t,ht.le⟩
      have l : j < i := by
        rcases (show z.val ∈ C from z.property) with ⟨r,hr⟩|hr
        · have hr' := hg.lt_iff_lt.mp (hr.trans_lt hi)
          exact lt_of_le_of_lt (le_of_not_gt (hmin r (b.property.2.le.trans_eq hr.symm))) hr'
        · obtain ⟨_,⟨r,rfl⟩,l,u⟩ := hr.1.2 _ b.property.2
          exact lt_of_le_of_lt (le_of_not_gt (hmin r l.le)) (hg.lt_iff_lt.mp (u.trans hi))
      exact ⟨⟨j,l⟩,hj,fun t ht => le_of_not_gt (hmin t ht)⟩
    choose p hp hm using pick
    have hmono : StrictMono p := by
      intro a b hab
      obtain ⟨_,⟨t,rfl⟩,l,u⟩ := b.property.1.2 a.val hab
      change (p a).val < (p b).val
      exact lt_of_le_of_lt (hm a t l.le) (hg.lt_iff_lt.mp (u.trans_le (hp b)))
    have size : #B < κ := lt_of_le_of_lt (mk_le_of_injective hmono.injective) small
    have sub' : C ∩ Iio z.val ⊆ g '' Iio i ∪ B := by
      rintro x ⟨(⟨t,rfl⟩|e),l⟩
      · exact Or.inl ⟨t,hg.lt_iff_lt.mp (lt_trans l hi),rfl⟩
      · exact Or.inr ⟨e.1,l⟩
    have bound := (mk_le_mk_of_subset sub').trans_lt ((mk_union_le _ _).trans_lt
      (add_lt_of_lt hk (mk_image_le.trans_lt small) size))
    apply bound.not_ge
    rw [← big]
    exact ⟨⟨fun t => ⟨t.val.val,t.val.property,t.property⟩,fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : ↥(C ∩ Iio z.val) => t.val) e))⟩⟩
  · have h : typeLT A ≤ typeLT C := by
      rw [type_le_iff']
      exact ⟨⟨⟨fun i => ⟨g i,Or.inl (mem_range_self _)⟩,fun _ _ h =>
        hg.injective (congrArg (fun x : C => x.val) h)⟩,Iff.rfl⟩⟩
    exact hord.ge.trans h
  · intro E hE hHE
    exact union_subset (sub.trans hHE) (fun _ h =>
      PcfProject.strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed
        (PcfProject.strictLimitPoints_mono (sub.trans hHE) h.1))


/-- Each club contains the entire guessed club at stationarily many
points of the specified stationary set. -/
def ClubGuessingOn (S : Set X) (κ : Cardinal.{u}) :=
  ∃ C : X → Set X, (∀ δ ∈ S, ClubBelow (C δ) δ ∧ typeLT (C δ) = κ.ord) ∧
    ∀ E, IsClub E → Stationary {δ ∈ S | C δ ⊆ E}

def CofinalityPoints (X : Type u) [LinearOrder X] (κ : Cardinal.{u}) :=
  {δ : X | δ ∈ PcfProject.StrictLimitPoints (Set.univ : Set X) ∧ Order.cof (Iio δ) = κ}

open PCF in
theorem cofinalityPoints_stationary (hk : κ.IsRegular) (hl : τ.IsRegular) (h : κ < τ) :
    Stationary (CofinalityPoints (Point τ) κ) := by
  intro E hE
  obtain ⟨δ,hδ,hm⟩ := club_cof_point hk hl h hE
  exact ⟨δ,⟨PcfProject.strictLimitPoints_mono (subset_univ _) hm,hδ⟩,
    PcfProject.strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed hm⟩

open PCF in
theorem shelah_club_guessing (hk : κ.IsRegular) (hl : τ.IsRegular)
    (hgap : Order.succ κ < τ) {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) κ) : ClubGuessingOn S κ := by
  classical
  obtain ⟨H,hH⟩ := stationary_drop_guess (isRegular_succ hk.aleph0_le) hl
    (Order.lt_succ κ) hgap hs (fun δ hm => (hS hm).2)
  have pick (δ : Point τ) : ∃ C, δ ∈ S → ClubBelow C δ ∧ typeLT C = κ.ord ∧
      (H δ ⊆ Iio δ → δ ∈ PcfProject.StrictLimitPoints (H δ) →
        ∀ E, IsClub E → H δ ⊆ E → C ⊆ E) := by
    by_cases hm : δ ∈ S
    · obtain ⟨ha,he⟩ := hS hm
      by_cases h : H δ ⊆ Iio δ ∧ δ ∈ PcfProject.StrictLimitPoints (H δ)
      · obtain ⟨C,hc,ht,hE⟩ := thin_club_guess hk.aleph0_le he h.1 h.2
        exact ⟨C,fun _ => ⟨hc,ht,fun _ _ => hE⟩⟩
      · have hi : δ ∈ PcfProject.StrictLimitPoints (Iio δ) := by
          refine ⟨ha.1,fun x hx => ?_⟩
          obtain ⟨y,_,hy,l⟩ := ha.2 x hx
          exact ⟨y,l,hy,l⟩
        obtain ⟨C,hc,ht,_⟩ := thin_club_guess hk.aleph0_le he Subset.rfl hi
        exact ⟨C,fun _ => ⟨hc,ht,fun e l => (h ⟨e,l⟩).elim⟩⟩
    · exact ⟨∅,fun h => (hm h).elim⟩
  choose C hC using pick
  refine ⟨C,fun δ hm => ⟨(hC δ hm).1,(hC δ hm).2.1⟩,?_⟩
  intro E hE B hB
  have hco : Order.cof (Point τ) = τ := (cof_toType _).trans hl.cof_ord
  have hn := (hk.aleph0_le.trans_lt ((Order.lt_succ κ).trans hgap)).ne'
  obtain ⟨δ,hm,hsub,hacc,he⟩ := hH _ (hE.inter (by rw [hco]; exact hn) hB)
  exact ⟨δ,⟨hm,(hC δ hm).2.2 hsub hacc E hE (he.trans inter_subset_left)⟩,
    PcfProject.strictLimitPoints_subset_of_dirSupClosed hB.dirSupClosed
      (PcfProject.strictLimitPoints_mono (he.trans inter_subset_right) hacc)⟩

end InfinitaryCombinatorics
