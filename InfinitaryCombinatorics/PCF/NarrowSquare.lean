import InfinitaryCombinatorics.PCF.ScaleReflection

/-!
# Very good scales from square of bounded width

Cummings, Foreman and Magidor, *Squares, scales and stationary reflection*,
Theorem 4, followed by the reflection obstruction of Theorem 5. We
allow every fixed width below the singular cardinal. At a given stage
and coordinate, the scale anticipates all the clubs that fit there.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {X I : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder I]
  {a : I → Cardinal.{u}} {κ μ : Cardinal.{u}}

/-- The same scale handles every short row in each family. At early
coordinates where the family is too wide, no obligation is imposed. -/
theorem TailScale.follow_families (F : TailScale a X) [NoMaxOrder X]
    (ha : ∀ j, (a j).IsRegular) (hi : PcfProject.SmallInitialSegments (alpha := X))
    (C : X → Set (Set X)) :
    ∃ G : TailScale a X, (∀ y, TailLT (F.seq y) (G.seq y)) ∧
      ∀ y x, x < y → ∀ c ∈ C y, x ∈ c → ∀ j, #(C y) < a j → #c < a j →
        G.seq x j < G.seq y j := by
  let B (y : X) (j : I) := {c : Set X | c ∈ C y ∧ #c < a j}
  let R (y : X) (j : I) := ⋃ c : B y j, c.val
  obtain ⟨G,hg,hh⟩ := F.follow_rows ha hi R
  refine ⟨G,hg,fun y x h c hc hx j hw hs => hh y x h j ?_ ?_⟩
  · exact mem_iUnion.mpr ⟨⟨c,hc,hs⟩,hx⟩
  have hb : B y j ⊆ C y := fun _ p => p.1
  exact (card_iUnion_lt_iff_forall_of_isRegular (ha j)
    ((mk_le_mk_of_subset hb).trans_lt hw)).mpr (fun c => c.property.2)

/-- The width bound is a *single* cardinal below κ. There is no
assumption that it lies below the first factor. Every point of
cofinality above the size of the index set is very good. -/
theorem TailScale.everywhereVeryGood_of_square (F : TailScale a (Point (Order.succ κ)))
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hm : μ < κ) (hs : SquareAtMost κ μ) :
    ∃ G : TailScale a (Point (Order.succ κ)), (∀ y, TailLT (F.seq y) (G.seq y)) ∧
      EverywhereVeryGood G.seq := by
  obtain ⟨C,hc,hw⟩ := hs
  have hr := isRegular_succ hk
  letI := Cardinal.noMaxOrder hr.aleph0_le
  obtain ⟨G,hg,hf⟩ := F.follow_families ha.regular
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular hr) C
  refine ⟨G,hg,fun δ hδ => ?_⟩
  have hd : δ ∈ PcfProject.StrictLimitPoints (Set.univ : Set (Point (Order.succ κ))) :=
    initial_acc (one_lt_aleph0.trans ((ha.large_index hk).trans_lt hδ))
      (fun x => ⟨x,mem_univ _,le_rfl⟩)
  obtain ⟨c,hc'⟩ := (hc δ hd).1
  obtain ⟨hr',ht,hcoh⟩ := (hc δ hd).2 c hc'
  apply veryGoodAt_of_cuts ha hk hm hr' ht _ hδ
  intro y hy hyc x hx hxy j hj hs
  exact hf y x hxy _ (hcoh y hy hyc) ⟨hx,hxy⟩ j
    ((hw y (PcfProject.strictLimitPoints_mono (subset_univ _) hyc)).trans_lt hj) hs

/-- Theorem 4 at any singular κ, using the unconditional singular
scale theorem to supply the initial scale. -/
theorem singular_everywhereVeryGood_of_square (hk : κ.IsSingular) (hm : μ < κ)
    (hs : SquareAtMost κ μ) :
    ∃ a : Point κ.ord.cof → Cardinal.{u}, StrictMono a ∧ Factors a κ ∧
      ∃ F : TailScale a (Point (Order.succ κ)), EverywhereVeryGood F.seq := by
  obtain ⟨a,h,ha,_,_,⟨F⟩⟩ := singular_scale hk
  obtain ⟨G,_,hg⟩ := F.everywhereVeryGood_of_square ha hk.aleph0_le hm hs
  exact ⟨a,h,ha,G,hg⟩

/-- Theorems 4 and 5 with their intervening scale supplied internally. -/
theorem not_simultaneous_of_squareAtMost (hk : κ.IsSingular) (hm : μ < κ)
    (hs : SquareAtMost κ μ) {T : Set (Point (Order.succ κ))} (ht : Stationary T) :
    ¬ Simultaneous (Point κ.ord.cof) T (Order.succ κ.ord.cof) := by
  obtain ⟨_,_,ha,F,hf⟩ := singular_everywhereVeryGood_of_square hk hm hs
  exact F.not_simultaneous hk ha hf.veryGood ht

end InfinitaryCombinatorics.PCF
