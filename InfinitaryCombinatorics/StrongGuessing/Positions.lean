import InfinitaryCombinatorics.StrongGuessing.Subrows

/-! # Ranks and consecutive points of a row

The rank of a member is the order type of the strict initial segment.
At a nonzero limit rank a closed row contains the ambient supremum.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


def position (s : Set X) (x : X) := typeLT (s ∩ Iio x : Set X)

theorem position_eq (m : x ∈ s) :
    position s x = typein LT.lt (⟨x,m⟩ : s) := by
  rw [position,← type_Iio_lt]
  exact Ordinal.type_eq.mpr ⟨⟨Equiv.Set.sep s (· < x),Iff.rfl⟩⟩

theorem position_cut (s : Set X) (h : x ≤ y) :
    position (s ∩ Iio y) x = position s x := by
  exact congrArg (fun T : Set X => typeLT T) (cut_cut s h)

theorem position_lt (m : x ∈ s) : position s x < typeLT s :=
  (position_eq m).trans_lt (typein_lt_type _ _)

theorem position_lt_iff (m : x ∈ s) (n : y ∈ s) : position s x < position s y ↔ x < y := by
  rw [position_eq m,position_eq n,typein_lt_typein]
  rfl

theorem position_inj (m : x ∈ s) (n : y ∈ s) (h : position s x = position s y) : x = y := by
  rw [position_eq m,position_eq n] at h
  exact congrArg Subtype.val (typein_injective _ h)

theorem position_surj {θ : Ordinal.{u}} (h : θ < typeLT s) :
    ∃ x ∈ s, position s x = θ := by
  obtain ⟨x,hx⟩ := typein_surj _ h
  exact ⟨x.val,x.property,(position_eq x.property).trans hx⟩

/-- Consecutive in the row, regardless of points outside it. -/
def Step (s : Set X) (x y : X) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x < y ∧ ∀ t ∈ s, x < t → y ≤ t

omit [WellFoundedLT X] in
theorem Step.isolated (a : Step s x y) : y ∉ StrictLimitPoints s := by
  intro h
  obtain ⟨v,m,xv,vy⟩ := h.2 _ a.2.2.1
  exact vy.not_ge (a.2.2.2 _ m xv)

theorem Step.rank (a : Step s x y) : Order.succ (position s x) = position s y := by
  apply le_antisymm (Order.succ_le_iff.mpr ((position_lt_iff a.1 a.2.1).mpr a.2.2.1))
  apply le_of_not_gt
  intro h
  obtain ⟨v,m,e⟩ := position_surj (h.trans (position_lt a.2.1))
  have xv := (position_lt_iff a.1 m).mp ((Order.lt_succ _).trans_eq e.symm)
  exact ((position_lt_iff m a.2.1).mp (e.trans_lt h)).not_ge (a.2.2.2 _ m xv)

theorem step_of_rank (m : x ∈ s) (n : y ∈ s)
    (eq : Order.succ (position s x) = position s y) : Step s x y := by
  refine ⟨m,n,(position_lt_iff m n).mp ((Order.lt_succ _).trans_eq eq),?_⟩
  intro t h xt
  have le := Order.succ_le_iff.mpr ((position_lt_iff m h).mpr xt)
  exact le_of_not_gt fun ty => ((position_lt_iff h n).mpr ty).not_ge (eq ▸ le)

omit [WellFoundedLT X] in
theorem Step.cut (a : Step s x y) (h : y < z) : Step (s ∩ Iio z) x y :=
  ⟨⟨a.1,a.2.2.1.trans h⟩,⟨a.2.1,h⟩,a.2.2.1,fun _ b => a.2.2.2 _ b.1⟩

omit [WellFoundedLT X] in
theorem Step.of_cut (a : Step (s ∩ Iio z) x y) : Step s x y := by
  refine ⟨a.1.1,a.2.1.1,a.2.2.1,?_⟩
  intro t h xt
  by_cases l : t < z
  · exact a.2.2.2 _ ⟨h,l⟩ xt
  exact (show y < z from a.2.1.2).le.trans (le_of_not_gt l)

theorem next_step (r : ClubBelow s z) (m : x ∈ s) : ∃ y, Step s x y := by
  obtain ⟨w,n,xw,_⟩ := r.2.1.2 _ (r.1 m)
  obtain ⟨y,⟨b,h⟩,p⟩ := wellFounded_lt.has_min {t | t ∈ s ∧ x < t} ⟨w,n,xw⟩
  exact ⟨y,m,b,h,fun _ a u => le_of_not_gt (p _ ⟨a,u⟩)⟩

theorem previous_step (r : ClubBelow s z) (n : y ∈ s)
    (earlier : ∃ x ∈ s, x < y) (isolated : y ∉ StrictLimitPoints s) :
    ∃ x, Step s x y := by
  obtain ⟨w,m,l⟩ := earlier
  have no : ¬ ∀ b < y, ∃ t ∈ s, b < t ∧ t < y := fun h => isolated ⟨⟨w,l⟩,h⟩
  push Not at no
  obtain ⟨v,vy,p⟩ := no
  have bdd : v ∈ upperBounds (s ∩ Iio y) := by
    intro t h
    exact le_of_not_gt fun vt => (p _ h.1 vt).not_gt h.2
  obtain ⟨x,h,minimal⟩ := wellFounded_lt.has_min (upperBounds (s ∩ Iio y)) ⟨v,bdd⟩
  have xy := (le_of_not_gt (minimal v bdd)).trans_lt vy
  have xs : x ∈ s := by
    by_contra e
    have wx := (h ⟨m,l⟩).lt_of_ne fun u => e (u ▸ m)
    refine e (r.2.2 x (xy.trans (r.1 n)) ⟨⟨w,wx⟩,?_⟩)
    intro a ax
    have fail : ¬ ∀ t ∈ s ∩ Iio y, t ≤ a := fun q => minimal a (fun {_} u => q _ u) ax
    push Not at fail
    obtain ⟨t,u,i⟩ := fail
    exact ⟨t,u.1,i,(h u).lt_of_ne fun g => e (g ▸ u.1)⟩
  exact ⟨x,xs,n,xy,fun _ m l => le_of_not_gt fun v => l.not_ge (h ⟨m,v⟩)⟩

theorem acc_of_position (r : ClubBelow s z) (n : y ∈ s)
    (hl : Order.IsSuccLimit (position s y)) : y ∈ StrictLimitPoints s := by
  by_contra a
  obtain ⟨x,m,e⟩ := position_surj (hl.bot_lt.trans (position_lt n))
  have xy := (position_lt_iff m n).mp (e.trans_lt hl.bot_lt)
  obtain ⟨v,h⟩ := previous_step r n ⟨x,m,xy⟩ a
  have lt := hl.succ_lt ((position_lt_iff h.1 n).mpr h.2.2.1)
  exact lt.ne h.rank

end InfinitaryCombinatorics.StrongGuessing
