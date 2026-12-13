import InfinitaryCombinatorics.Principles.SquareTree

/-! Minimal walks. The word for a walk records the positions of its steps.
To determine all words ending at or below i, record instead the finite list
of cuts at i encountered on the walk down to i. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}

structure WalkSystem (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] [WellFoundedLT X] where
  C : X → Set X
  below : ∀ z, C z ⊆ Iio z
  cofinal : ∀ {i z}, i < z → ∃ t ∈ C z, i ≤ t
  short : ∀ z, typeLT (C z) ≤ κ.ord
  thin : ∀ i, #{s | ∃ z, i < z ∧ s = C z ∩ Iio i} ≤ κ

namespace WalkSystem
variable (W : WalkSystem κ X)
noncomputable section

def cuts (i : X) := {s | ∃ z, i < z ∧ s = W.C z ∩ Iio i}

def step {i z : X} (h : i < z) : X :=
  wellFounded_lt.min (W.C z ∩ Ici i) (by
    obtain ⟨t,ht,h'⟩ := W.cofinal h
    exact ⟨t,ht,h'⟩)

theorem step_mem {i z : X} (h : i < z) : W.step h ∈ W.C z ∩ Ici i :=
  wellFounded_lt.min_mem _ _

theorem step_lt {i z : X} (h : i < z) : W.step h < z :=
  W.below z (W.step_mem h).1

theorem step_le {i z t : X} (h : i < z) (ht : t ∈ W.C z) (hi : i ≤ t) : W.step h ≤ t :=
  wellFounded_lt.min_le (s := W.C z ∩ Ici i) ⟨ht,hi⟩

def pos {i z : X} (h : i < z) : W.C z := ⟨W.step h,(W.step_mem h).1⟩

theorem rank_eq {i z : X} (h : i < z) :
    typein LT.lt (W.pos h) = typeLT ↥(W.C z ∩ Iio i) := by
  rw [← type_Iio_lt]
  apply le_antisymm
  · rw [type_le_iff']
    refine ⟨⟨⟨fun a => ⟨a.val.val,a.val.property,?_⟩,?_⟩,Iff.rfl⟩⟩
    · exact lt_of_not_ge fun ha => (show a.val.val < W.step h from a.property).not_ge
        (W.step_le h a.val.property ha)
    · exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg
        (fun a : ↥(W.C z ∩ Iio i) => a.val) he))
  · rw [type_le_iff']
    exact ⟨⟨⟨fun a => ⟨⟨a.val,a.property.1⟩,lt_of_lt_of_le a.property.2 (W.step_mem h).2⟩,
      fun _ _ he => Subtype.ext (congrArg (fun a : Iio (W.pos h) => a.val.val) he)⟩,Iff.rfl⟩⟩

theorem rank_lt {i z : X} (h : i < z) : typein LT.lt (W.pos h) < typeLT κ.ord.ToType := by
  rw [type_toType]
  exact (typein_lt_type _ _).trans_le (W.short z)

def digit {i z : X} (h : i < z) : κ.ord.ToType :=
  (typein_surj _ (W.rank_lt h)).choose

theorem digit_rank {i z : X} (h : i < z) :
    typein LT.lt (W.digit h) = typein LT.lt (W.pos h) :=
  (typein_surj _ (W.rank_lt h)).choose_spec

local instance : WellFoundedRelation X := ⟨(· < ·),wellFounded_lt⟩

def word (i z : X) : List κ.ord.ToType :=
  if h : i < z then W.digit h :: word i (W.step h) else []
termination_by z
decreasing_by exact W.step_lt h

theorem word_inj (z : X) {i j : X} (hi : i ≤ z) (hj : j ≤ z)
    (he : W.word i z = W.word j z) : i = j := by
  induction z using WellFoundedLT.induction generalizing i j with
  | ind z ih =>
    conv_lhs at he => rw [word]
    conv_rhs at he => rw [word]
    split at he <;> rename_i h
    · split at he <;> rename_i h'
      · obtain ⟨hd,hw⟩ := List.cons.inj he
        have eq : W.pos h = W.pos h' := typein_injective LT.lt
          ((W.digit_rank h).symm.trans ((congrArg (typein LT.lt) hd).trans (W.digit_rank h')))
        have heq : W.step h = W.step h' := congrArg Subtype.val eq
        rw [heq] at hw
        exact ih _ (W.step_lt h') ((W.step_mem h).2.trans_eq heq) (W.step_mem h').2 hw
      · contradiction
    · split at he <;> rename_i h'
      · contradiction
      · exact (hi.antisymm (le_of_not_gt h)).trans (hj.antisymm (le_of_not_gt h')).symm

def tape (i z : X) : List (W.cuts i) :=
  if h : i < z then ⟨_,z,h,rfl⟩ :: tape i (W.step h) else []
termination_by z
decreasing_by exact W.step_lt h

theorem tape_eq {i z z' : X} (hz : i ≤ z) (hz' : i ≤ z') (he : W.tape i z = W.tape i z')
    (j : X) (hj : j ≤ i) : W.word j z = W.word j z' := by
  induction z using WellFoundedLT.induction generalizing z' with
  | ind z ih =>
    conv_lhs at he => rw [tape]
    conv_rhs at he => rw [tape]
    by_cases h : i < z
    · rw [dif_pos h] at he
      by_cases h' : i < z'
      · rw [dif_pos h'] at he
        obtain ⟨hd,ht⟩ := List.cons.inj he
        have eq : W.C z ∩ Iio i = W.C z' ∩ Iio i := congrArg Subtype.val hd
        have u := hj.trans_lt h
        have v := hj.trans_lt h'
        have dij : W.digit u = W.digit v := by
          apply typein_injective LT.lt
          rw [digit_rank,digit_rank,rank_eq,rank_eq]
          have e : W.C z ∩ Iio j = W.C z' ∩ Iio j := by
            simpa only [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio hj)] using
              congrArg (fun s => s ∩ Iio j) eq
          rw [e]
        conv_lhs => rw [word,dif_pos u,dij]
        conv_rhs => rw [word,dif_pos v]
        by_cases low : ∃ t ∈ W.C z ∩ Iio i, j ≤ t
        · obtain ⟨t,ht,hjt⟩ := low
          have ht' : t ∈ W.C z' ∩ Iio i := eq ▸ ht
          have a : W.step u ∈ W.C z ∩ Iio i :=
            ⟨(W.step_mem u).1,lt_of_le_of_lt (W.step_le u ht.1 hjt) ht.2⟩
          have b : W.step v ∈ W.C z' ∩ Iio i :=
            ⟨(W.step_mem v).1,lt_of_le_of_lt (W.step_le v ht'.1 hjt) ht'.2⟩
          rw [eq] at a
          rw [← eq] at b
          rw [le_antisymm (W.step_le u b.1 (W.step_mem v).2) (W.step_le v a.1 (W.step_mem u).2)]
        · have a : i ≤ W.step u := le_of_not_gt fun hlt =>
            low ⟨_,⟨(W.step_mem u).1,hlt⟩,(W.step_mem u).2⟩
          rw [eq] at low
          have b : i ≤ W.step v := le_of_not_gt fun hlt =>
            low ⟨_,⟨(W.step_mem v).1,hlt⟩,(W.step_mem v).2⟩
          have same {t : X} (h1 : i < t) (h2 : j < t) (ha : i ≤ W.step h2) :
              W.step h2 = W.step h1 := le_antisymm
            (W.step_le h2 (W.step_mem h1).1 (hj.trans (W.step_mem h1).2))
            (W.step_le h1 (W.step_mem h2).1 ha)
          rw [same h u a,same h' v b,ih _ (W.step_lt h) (W.step_mem h).2 (W.step_mem h').2 ht]
      · simp [h'] at he
    · rw [dif_neg h] at he
      by_cases h' : i < z'
      · simp [h'] at he
      · rw [← hz.antisymm (le_of_not_gt h),← hz'.antisymm (le_of_not_gt h')]

end
end WalkSystem
end InfinitaryCombinatorics
