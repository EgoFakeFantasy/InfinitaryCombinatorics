import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Codes for bounded cuts and a club which also anticipates itself

The extra cut index makes the codes along a cofinal sequence distinct,
including on intervals on which the set being guessed is constant.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] {L : Cardinal.{u}}

structure CutBook (X : Type u) [LinearOrder X] where
  tag : X → Set X → X
  read : X → Set X
  decode : ∀ x A, read (tag x A) = A ∩ Iio x
  local_tag : ∀ x A, tag x (A ∩ Iio x) = tag x A
  unique : ∀ {x y A B}, tag x A = tag y B → x = y

theorem cutBook_of_power (h : ℵ₀ ≤ #X) (hp : ∀ x : X, 2 ^ #(Iio x) ≤ #X) :
    Nonempty (CutBook X) := by
  classical
  have hsize : #(Σ x : X, Set (Iio x)) ≤ #X := by
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' le_rfl ?_).trans_eq (mul_eq_self h))
    exact ciSup_le' fun i => mk_set.trans_le (hp i)
  obtain ⟨e⟩ := hsize
  let B (x : X) (A : Set X) := (Subtype.val : Iio x → X) ⁻¹' A
  let read := Function.extend e (fun p => Subtype.val '' p.2) (fun _ => ∅)
  refine ⟨fun x A => e ⟨x,B x A⟩,read,?_,?_,fun h => congrArg Sigma.fst (e.injective h)⟩
  · intro x A
    unfold read
    rw [e.injective.extend_apply]
    exact image_preimage_eq_inter_range.trans (by rw [Subtype.range_coe])
  · intro x A
    have : B x (A ∩ Iio x) = B x A := by
      ext i
      exact and_iff_left i.property
    simp only [this]

theorem cutBook_of_gch (h : ℵ₀ ≤ L) (hg : 2 ^ L = Order.succ L) :
    Nonempty (CutBook (Point (Order.succ L))) := by
  apply cutBook_of_power
  · rw [mk_ord_toType]
    exact h.trans (Order.le_succ _)
  intro x
  rw [mk_ord_toType]
  exact (power_le_power_left (by simp) (Order.lt_succ_iff.mp (initial_small x))).trans_eq hg

/-- Club-valued rules may depend on the actual earlier trace of the output club. -/
theorem self_diagonal_club [WellFoundedLT X] (hn : Order.cof X ≠ ℵ₀)
    (hi : SmallInitialSegments (alpha := X)) {D : Set X} (hd : IsClub D)
    (R : X → Set X → Set X) (hr : ∀ y B, IsClub (R y B)) :
    ∃ C : Set X, IsClub C ∧ C = D ∩ DiagonalInter (fun y => R y (C ∩ Iio y)) := by
  let step (x : X) (v : ∀ y, y < x → Prop) :=
    x ∈ D ∧ ∀ y, ∀ h : y < x, x ∈ R y {z | ∃ h' : z < y, v z (h'.trans h)}
  let g : X → Prop := wellFounded_lt.fix step
  let C := {x | g x}
  have he : C = D ∩ DiagonalInter (fun y => R y (C ∩ Iio y)) := by
    ext x
    change g x ↔ _
    have hf : g x = step x (fun y _ => g y) := WellFounded.fix_eq _ _ _
    rw [hf]
    have hu (y : X) : {z | ∃ _ : z < y, g z} = C ∩ Iio y := by
      ext z
      simp [C,and_comm]
    simp only [step,hu,mem_inter_iff,DiagonalInter,mem_setOf_eq]
  exact ⟨C,he.symm ▸ hd.inter hn
    (diagonalClubHypothesis_of_small_initial_segments hn hi _ (fun y => hr y (C ∩ Iio y))),he⟩

theorem CutBook.closed_club [WellFoundedLT X] [NoMaxOrder X] (b : CutBook X)
    (hn : Order.cof X ≠ ℵ₀) (hi : SmallInitialSegments (alpha := X))
    {D : Set X} (hd : IsClub D) (A : Set X) :
    ∃ C : Set X, IsClub C ∧ C ⊆ D ∧
      ∀ x ∈ C, ∀ y < x, b.tag y A < x ∧ b.tag y C < x := by
  choose up hup using fun x : X => exists_gt x
  let R (y : X) (B : Set X) := Ici (up (max (b.tag y A) (b.tag y B)))
  obtain ⟨C,hC,he⟩ := self_diagonal_club hn hi hd R (fun _ _ => PcfProject.isClub_Ici _)
  refine ⟨C,hC,he.subset.trans inter_subset_left,fun x hx y hy => ?_⟩
  have h : up (max (b.tag y A) (b.tag y (C ∩ Iio y))) ≤ x := (he.subset hx).2 y hy
  rw [b.local_tag] at h
  exact max_lt_iff.mp ((hup _).trans_le h)

theorem large_segments (L : Cardinal.{u}) :
    ∃ t : Point (Order.succ L), ∀ x, t ≤ x → #(Iio x) = L := by
  have hle : L.ord < typeLT (Point (Order.succ L)) := by
    rw [Ordinal.type_toType]
    exact ord_lt_ord.mpr (Order.lt_succ _)
  obtain ⟨t,ht⟩ := Ordinal.typein_surj _ hle
  have ht' : #(Iio t) = L := (congrArg Ordinal.card ht).trans (card_ord L)
  exact ⟨t,fun x hx => le_antisymm (Order.lt_succ_iff.mp (initial_small x))
    (ht'.symm.trans_le (mk_le_mk_of_subset (Iio_subset_Iio hx)))⟩

theorem power_le_of_traces (x : X) (r : X → Set X)
    (h : ∀ A : Set X, ∃ i, r i ∩ Iio x = A ∩ Iio x) :
    2 ^ #(Iio x) ≤ #X := by
  rw [← mk_set]
  choose e he using fun A : Set (Iio x) => h (Subtype.val '' A)
  have he' (A : Set (Iio x)) : r (e A) ∩ Iio x = Subtype.val '' A :=
    (he A).trans (inter_eq_self_of_subset_left (fun _ hx => by
      obtain ⟨i,_,rfl⟩ := hx
      exact i.property))
  refine ⟨⟨e,fun A B hab => ?_⟩⟩
  exact Set.image_injective.mpr Subtype.val_injective
    ((he' A).symm.trans (by rw [hab,he']))

theorem cutBook_iff_gch (h : ℵ₀ ≤ L) :
    Nonempty (CutBook (Point (Order.succ L))) ↔ 2 ^ L = Order.succ L := by
  refine ⟨fun ⟨b⟩ => ?_,cutBook_of_gch h⟩
  obtain ⟨t,ht⟩ := large_segments L
  have hp := power_le_of_traces t b.read (fun A => ⟨b.tag t A,by rw [b.decode,inter_assoc,inter_self]⟩)
  rw [ht t le_rfl,mk_ord_toType] at hp
  exact le_antisymm hp (Order.succ_le_iff.mpr (cantor _))

end InfinitaryCombinatorics.PCF
