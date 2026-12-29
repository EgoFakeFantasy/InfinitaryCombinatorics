import InfinitaryCombinatorics.Principles.ClubEnumeration

/-!
# Cuts and successor gaps in a club enumeration

The two descents in the proof of weak club guessing use the same fact:
a nonempty initial cut of a closed set has a last point. This version
only assumes closure through the bound of the cut.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

namespace WeakClubGuessing

/-- The last element of a nonempty closed cut, without choosing a bottom. -/
theorem greatest_cut {C : Set X} {y : X} (hne : (C ∩ Iic y).Nonempty)
    (hc : ∀ z ≤ y, z ∈ PcfProject.StrictLimitPoints C → z ∈ C) :
    ∃ z, IsGreatest (C ∩ Iic y) z := by
  let A := C ∩ Iic y
  have hy : y ∈ upperBounds A := fun _ hx => hx.2
  obtain ⟨z,hz,hm⟩ := wellFounded_lt.has_min (upperBounds A) ⟨y,hy⟩
  have l : z ≤ y := le_of_not_gt (hm y hy)
  refine ⟨z,⟨?_,l⟩,hz⟩
  by_contra hn
  apply hn
  apply hc z l
  have lt (x : X) (hx : x ∈ A) : x < z :=
    lt_of_le_of_ne (hz hx) (fun e => hn (e ▸ hx.1))
  constructor
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x,lt x hx⟩
  · intro b hb
    by_contra h
    exact hm b (fun x hx => le_of_not_gt fun e => h ⟨x,hx.1,e,lt x hx⟩) hb

/-- Countable intersections at uncountable cofinality, across universes. -/
theorem omega_inter (hc : ℵ₀ < Order.cof X) {C : ℕ → Set X} (hC : ∀ n, IsClub (C n)) :
    IsClub (⋂ n, C n) := by
  apply IsClub.iInter hc.ne' _ hC
  simpa using hc

/-- A countable decreasing construction, including each intermediate witness. -/
theorem sequence {A : Type u} (a : A) {R : A → A → Prop} (step : ∀ b, ∃ c, R b c) :
    ∃ f : ℕ → A, ∀ n, R (f n) (f (n+1)) := by
  choose g hg using step
  exact ⟨Nat.rec a (fun _ b => g b),fun _ => hg _⟩

variable [SuccOrder K]

/-- An open successor interval of the row meets E. -/
def Gap (f : K → X) (E : Set X) (i : K) : Prop :=
  ∃ y ∈ E, f i < y ∧ y < f (Order.succ i)

omit [WellFoundedLT X] [WellFoundedLT K] in
/-- If refinement keeps both rows' common floor at y, the old gap
at this floor must have survived. -/
theorem gap_of_floor [NoMaxOrder K] {f : K → X} (h : StrictMono f)
    {E : Set X} {y z : X} (hy : y ∈ E) (hz : IsGreatest (range f ∩ Iic y) z)
    (l : z < y) {i : K} (he : f i = z) : Gap f E i := by
  refine ⟨y,hy,he.trans_lt l,lt_of_not_ge fun hb => ?_⟩
  exact (he.symm.trans_lt (h (Order.lt_succ i))).not_ge (hz.2 ⟨mem_range_self _,hb⟩)

end WeakClubGuessing
end InfinitaryCombinatorics
