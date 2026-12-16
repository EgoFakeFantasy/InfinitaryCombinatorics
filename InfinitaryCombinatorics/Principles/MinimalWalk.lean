import InfinitaryCombinatorics.Principles.WalkRows
import Mathlib.Data.List.Chain

/-! Minimal walks in descending order. `upper i z` excludes the target,
while `walk i z` includes it. Both are empty for a reversed interval.
The latter is characterized by its endpoints and the local minimum rule. -/
namespace InfinitaryCombinatorics.WalkRows
open Set
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)
noncomputable section
local instance : WellFoundedRelation X := ⟨(· < ·),wellFounded_lt⟩

def upper (i z : X) : List X :=
  if h : i < z then z :: upper i (W.step h) else []
termination_by z
decreasing_by exact W.step_lt h

def walk (i z : X) : List X := if i ≤ z then W.upper i z ++ [i] else []

theorem upper_cons {i z : X} (h : i < z) :
    W.upper i z = z :: W.upper i (W.step h) := by rw [upper,dite_eq_left h]

theorem upper_nil {i z : X} (h : z ≤ i) : W.upper i z = [] := by
  rw [upper,dite_eq_right (not_lt.mpr h)]

@[simp] theorem walk_self (i : X) : W.walk i i = [i] := by
  simp [walk,W.upper_nil le_rfl]

theorem walk_cons {i z : X} (h : i < z) : W.walk i z = z :: W.walk i (W.step h) := by
  have l : i ≤ W.step h := (W.step_mem h).2
  simp only [walk,ite_eq_left h.le,ite_eq_left l,W.upper_cons h,List.cons_append]

theorem starts {i z : X} (h : i ≤ z) : ∃ l, W.walk i z = z :: l := by
  rcases h.eq_or_lt with rfl | lt
  · exact ⟨[],W.walk_self _⟩
  exact ⟨_,W.walk_cons lt⟩

theorem mem_walk {i z x : X} (h : i ≤ z) :
    x ∈ W.walk i z ↔ x ∈ W.upper i z ∨ x = i := by simp [walk,h]

theorem upper_bounds {i z x : X} (m : x ∈ W.upper i z) : i < x ∧ x ≤ z := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rw [upper] at m
    split at m
    · next h =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨h,le_rfl⟩
      obtain ⟨a,b⟩ := ih _ (W.step_lt h) m
      exact ⟨a,b.trans (W.step_lt h).le⟩
    simp at m

theorem walk_bounds {i z x : X} (m : x ∈ W.walk i z) : i ≤ x ∧ x ≤ z := by
  by_cases l : i ≤ z
  · rcases (W.mem_walk l).mp m with m | rfl
    · exact ⟨(W.upper_bounds m).1.le,(W.upper_bounds m).2⟩
    exact ⟨le_rfl,l⟩
  simp [walk,l] at m

theorem descending (i z : X) : (W.walk i z).Pairwise (· > ·) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rcases lt_trichotomy i z with h|rfl|h
    · rw [W.walk_cons h,List.pairwise_cons]
      exact ⟨fun _ m => (W.walk_bounds m).2.trans_lt (W.step_lt h),ih _ (W.step_lt h)⟩
    · simp
    simp [walk,h.not_ge]

theorem nodup (i z : X) : (W.walk i z).Nodup :=
  (W.descending i z).imp fun h => ne_of_gt h

/-- The next point is the least member of this row above or at the target. -/
def Next (i z t : X) : Prop := IsLeast (W.C z ∩ Ici i) t

theorem next_iff {i z t : X} (h : i < z) : W.Next i z t ↔ W.step h = t := by
  have least : W.Next i z (W.step h) :=
    ⟨W.step_mem h,fun _ h' => W.step_le h h'.1 h'.2⟩
  exact ⟨fun ht => IsLeast.unique least ht,fun eq => eq ▸ least⟩

theorem chain (i z : X) : (W.walk i z).IsChain (W.Next i) := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rcases lt_trichotomy i z with h|rfl|h
    · have tail := ih _ (W.step_lt h)
      obtain ⟨l,eq⟩ := W.starts (show i ≤ W.step h from (W.step_mem h).2)
      rw [W.walk_cons h,eq]
      rw [eq] at tail
      exact .cons_cons ((W.next_iff h).mpr rfl) tail
    · rw [W.walk_self]
      exact .singleton _
    rw [walk,ite_eq_right h.not_ge]
    exact .nil

/-- Termination at the target and the local rule uniquely determine a walk. -/
theorem unique {i z : X} {l : List X} (stop : i ∈ z :: l)
    (links : (z :: l).IsChain (W.Next i)) : W.walk i z = z :: l := by
  induction l generalizing z with
  | nil =>
    have e : i = z := by simpa using stop
    subst z
    exact W.walk_self _
  | cons t l ih =>
    cases links with
    | cons_cons edge rest =>
      have lt := lt_of_le_of_lt (show i ≤ t from edge.1.2)
        (show t < z from W.below _ edge.1.1)
      rw [W.walk_cons lt,(W.next_iff lt).mp edge,ih (List.mem_cons.mp stop |>.resolve_left lt.ne) rest]

theorem one_step {i z : X} (h : i < z) : W.walk i z = [z,i] ↔ i ∈ W.C z := by
  rw [W.walk_cons h,List.cons.injEq,← W.step_eq_iff h]
  constructor
  · rintro ⟨_,e⟩
    obtain ⟨l,eq⟩ := W.starts (show i ≤ W.step h from (W.step_mem h).2)
    exact (List.cons.inj (eq.symm.trans e)).1
  rintro e
  exact ⟨rfl,by rw [e,W.walk_self]⟩

end
end InfinitaryCombinatorics.WalkRows
