import Mathlib.Data.Set.Finite.Lemmas
import InfinitaryCombinatorics.Principles.Square

namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

/-- A cofinal ω-sequence on the ground order. -/
def LadderAt (f : ℕ → X) (x : X) : Prop :=
  StrictMono f ∧ (∀ n, f n < x) ∧ ∀ y < x, ∃ n, y < f n

def OmegaPoints (X : Type u) [LinearOrder X] : Set X := {x | ∃ f, LadderAt f x}

theorem LadderAt.initial_finite {x : X} {f : ℕ → X} (hf : LadderAt f x)
    {y} (hy : y < x) : (range f ∩ Iio y).Finite := by
  obtain ⟨n,hn⟩ := hf.2.2 y hy
  apply ((finite_lt_nat n).image f).subset
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  exact ⟨i,hf.1.lt_iff_lt.mp (lt_trans hi hn),rfl⟩

theorem LadderAt.no_acc {x : X} {f : ℕ → X} (hf : LadderAt f x)
    {y} (hy : y < x) (ha : y ∈ PcfProject.StrictLimitPoints (range f)) : False := by
  obtain ⟨a,ha'⟩ := ha.1
  obtain ⟨t,ht,h1,h2⟩ := ha.2 a ha'
  obtain ⟨b,hb,hmax⟩ := Set.exists_max_image _ id (hf.initial_finite hy) ⟨t,ht,h2⟩
  obtain ⟨c,hc,h3,h4⟩ := ha.2 b hb.2
  exact h3.not_ge (hmax c ⟨hc,h4⟩)

theorem LadderAt.club {x : X} {f : ℕ → X} (hf : LadderAt f x) : ClubBelow (range f) x := by
  refine ⟨range_subset_iff.mpr hf.2.1, ⟨⟨_,hf.2.1 0⟩,?_⟩,
    fun _ hy ha => (hf.no_acc hy ha).elim⟩
  intro y hy
  obtain ⟨n,hn⟩ := hf.2.2 y hy
  exact ⟨f n,mem_range_self _,hn,hf.2.1 n⟩

/-- Recursively dominate the prescribed cofinal sequence inside the club. -/
theorem ladder_inside {x : X} {s : Set X} (hs : x ∈ PcfProject.StrictLimitPoints s)
    (f : ℕ → Iio x) (hf : ∀ y < x, ∃ n, y ≤ (f n).val) :
    ∃ g, LadderAt g x ∧ range g ⊆ s := by
  have step (a : Iio x) : ∃ b : Iio x, a < b ∧ b.val ∈ s := by
    obtain ⟨b,hb,h1,h2⟩ := hs.2 _ a.property
    exact ⟨⟨b,h2⟩,h1,hb⟩
  choose t ht hm using step
  let g : ℕ → Iio x := Nat.rec (motive := fun _ => Iio x) (t (f 0))
    (fun n a => t (max a (f (n+1))))
  have hg (n) : g (n+1) = t (max (g n) (f (n+1))) := rfl
  have hinc : StrictMono g := strictMono_nat_of_lt_succ fun n => by
    rw [hg]
    exact (le_max_left _ _).trans_lt (ht _)
  refine ⟨fun n => (g n).val,⟨fun _ _ h => hinc h, fun n => (g n).property,?_⟩,?_⟩
  · intro y hy
    obtain ⟨n,hn⟩ := hf y hy
    have h : f n < g n := by
      cases n with
      | zero => exact ht (f 0)
      | succ n => rw [hg]; exact (le_max_right _ _).trans_lt (ht _)
    exact ⟨n,hn.trans_lt h⟩
  · rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact hm (f 0)
    | succ n => exact hm (max (g n) (f (n+1)))

theorem omegaPoints_stationary [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    (hc : ℵ₀ < Order.cof X) : Stationary (OmegaPoints X) := by
  classical
  letI := WellFoundedLT.toOrderBot X
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  intro D hd
  have step (x : X) : ∃ y ∈ D, x < y := by
    obtain ⟨z,hz⟩ := exists_gt x
    obtain ⟨y,hy,h⟩ := hd.isCofinal z
    exact ⟨y,hy,hz.trans_le h⟩
  choose t ht hgt using step
  let g : ℕ → X := Nat.rec (motive := fun _ => X) (t ⊥) (fun _ x => t x)
  have hs (n) : g n < g (n+1) := hgt (g n)
  have hb : BddAbove (range g) := BddAbove.of_not_isCofinal fun h =>
    hc.not_ge ((Order.cof_le h).trans (by simpa using mk_range_le_lift (f := g)))
  have hl : LadderAt g (sSup (range g)) := by
    refine ⟨strictMono_nat_of_lt_succ hs,fun n =>
      (hs n).trans_le (le_csSup hb (mem_range_self (f := g) (n+1))),fun y hy => ?_⟩
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (lt_csSup_iff hb (range_nonempty g)).mp hy
    exact ⟨n,hn⟩
  refine ⟨_,⟨g,hl⟩,PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
    (PcfProject.strictLimitPoints_mono ?_ hl.club.2.1)⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => exact ht ⊥
  | succ n => exact ht (g n)

end InfinitaryCombinatorics
