import InfinitaryCombinatorics.Principles.ClubEnumeration

/-!
# Moving successor entries of a club enumeration

The new entry at a successor index may be anywhere in the preceding
half-open interval. The interlacing inequalities alone imply that
strict limit points of the new range still occur in that range.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

namespace ClubEnumeration

variable {f g : K → X}
omit [WellFoundedLT X] [WellFoundedLT K] in
theorem interlace (hf : ClubEnumeration δ f) (le : ∀ i, g i ≤ f i)
    (lt : ∀ i j, i < j → f i < g j) [NoMaxOrder K] : ClubEnumeration δ g := by
  have mono : StrictMono g := fun i j h => (le i).trans_lt (lt i j h)
  have bd (i) := (le i).trans_lt (hf.below i)
  refine ⟨mono,range_subset_iff.mpr bd,⟨hf.club.2.1.1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hf.above x hx
    obtain ⟨j,hj⟩ := exists_gt i
    exact ⟨g j,mem_range_self j,hi.trans (lt i j hj),bd j⟩
  · intro y hy lim
    have old : y ∈ PcfProject.StrictLimitPoints (range f) := by
      refine ⟨lim.1,fun b hb => ?_⟩
      obtain ⟨_,⟨i,rfl⟩,l,k⟩ := lim.2 b hb
      obtain ⟨_,⟨j,rfl⟩,a,c⟩ := lim.2 _ k
      exact ⟨_,mem_range_self i,l.trans_le (le i),(lt i j (mono.lt_iff_lt.mp a)).trans c⟩
    obtain ⟨i,rfl⟩ := hf.club.2.2 y hy old
    refine ⟨i,le_antisymm (le i) (le_of_not_gt fun l => ?_)⟩
    obtain ⟨_,⟨j,rfl⟩,a,c⟩ := lim.2 _ l
    exact (lt i j (mono.lt_iff_lt.mp a)).not_ge c.le

variable [SuccOrder K] [NoMaxOrder K]

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem replace_successors (hf : ClubEnumeration δ f) {p : K → X}
    (hp : ∀ i, f i < p i ∧ p i ≤ f (Order.succ i)) :
    ∃ g : K → X, ClubEnumeration δ g ∧ ∀ i, g (Order.succ i) = p i := by
  classical
  let g (j : K) := if h : ∃ i, Order.succ i = j then p h.choose else f j
  have eq (i) : g (Order.succ i) = p i := by
    have h : ∃ k, Order.succ k = Order.succ i := ⟨i,rfl⟩
    exact (dite_eq_left h).trans (congrArg p (Order.succ_injective h.choose_spec))
  refine ⟨g,hf.interlace ?_ ?_,eq⟩
  · intro j
    by_cases h : ∃ i, Order.succ i = j
    · obtain ⟨i,rfl⟩ := h
      exact (eq i).trans_le (hp i).2
    · simp [g,h]
  · intro i j hij
    by_cases h : ∃ k, Order.succ k = j
    · obtain ⟨k,rfl⟩ := h
      have l : i ≤ k := Order.lt_succ_iff.mp hij
      exact ((hf.strict.monotone l).trans_lt (hp k).1).trans_eq (eq k).symm
    · simpa only [g,dite_eq_right h] using hf.strict hij

omit [WellFoundedLT X] [WellFoundedLT K] [NoMaxOrder K] in
theorem successor_hit_limit (hf : ClubEnumeration δ f)
    {D : Set X} (hs : Stationary {i | f (Order.succ i) ∈ D}) :
    δ ∈ PcfProject.StrictLimitPoints D := by
  refine ⟨hf.club.2.1.1,fun x hx => ?_⟩
  obtain ⟨i,l⟩ := hf.above x hx
  obtain ⟨j,hj,k⟩ := hs _ (PcfProject.isClub_Ici i)
  exact ⟨_,hj,l.trans_le (hf.strict.monotone ((show i ≤ j from k).trans (Order.le_succ j))),
    hf.below _⟩

end ClubEnumeration
end InfinitaryCombinatorics
