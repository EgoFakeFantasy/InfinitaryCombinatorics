import InfinitaryCombinatorics.MAD.WeightBand
import InfinitaryCombinatorics.MAD.PastedMod

/-!
# Decomposing a spectrum code along its rows

On the union of the unmarked rows the low ideal applies. On its
complement the high ideal applies. Changing finitely many row choices
costs only finitely many points.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set MADTheory

def region (s : Set ℕ) : Set ℕ := ⋃ n ∈ sᶜ, rows n

theorem mem_region {s : Set ℕ} {x n : ℕ} (hx : x ∈ rows n) :
    x ∈ region s ↔ n ∉ s := by
  constructor
  · intro m
    obtain ⟨i,out,hi⟩ := mem_iUnion₂.mp m
    have eq : i = n := by_contra fun ne => disjoint_left.mp (dis ne) hi hx
    exact eq ▸ out
  exact fun h => mem_iUnion₂.mpr ⟨n,h,hx⟩

theorem finite_region_diff {s t : Set ℕ} (sub : AlmostSubset s t) :
    (region t \ region s).Finite := by
  apply (Set.Finite.biUnion (show (s \ t).Finite from sub) (fun i _ => fin i)).subset
  intro x hx
  obtain ⟨n,out,m⟩ := mem_iUnion₂.mp hx.1
  exact mem_iUnion₂.mpr ⟨n,⟨by_contra fun h => hx.2 ((mem_region m).2 h),out⟩,m⟩

private theorem agree_on_rows {s t U : Set ℕ}
    (same : ∀ n, ∀ x ∈ rows n, x ∈ U → allowance s n = allowance t n) :
    AgreeBelow (ideal s) (ideal t) U := by
  intro S sub
  rw [ideal,ideal,small_iff fin,small_iff fin]
  refine exists_congr fun k => forall_congr' fun n => ?_
  rcases (S ∩ rows n).eq_empty_or_nonempty with e|⟨x,xs,xn⟩
  · simp [e]
  rw [same n x xn (sub xs)]

theorem pasted (s : Set ℕ) : Pasted (ideal ∅) (ideal univ) (ideal s) (region s) := by
  constructor
  · apply agree_on_rows
    intro n x m h
    simp [allowance,(mem_region m).mp h]
  apply agree_on_rows
  intro n x m h
  have mem : n ∈ s := by_contra fun out => h ((mem_region m).mpr out)
  simp [allowance,mem]

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
