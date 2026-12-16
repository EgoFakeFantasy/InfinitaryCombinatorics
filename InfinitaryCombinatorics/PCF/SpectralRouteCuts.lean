import InfinitaryCombinatorics.PCF.SpectralRoute

/-!
# Sparse cuts on a family of limits

A cut is chosen below each given limit. For any vertex rank,
strictly fewer than that rank many cuts may fall below it.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y J : Type u} {b : X → Cardinal.{u}} {d : Y → Cardinal.{u}}
    {A B : Set Y} {θ : Cardinal.{u}}

/-- A schedule limits how many targets can call on each vertex. -/
def RouteCuts (b : X → Cardinal.{u}) (d : Y → Cardinal.{u}) (A : Set Y) : Prop :=
  ∃ p : Y → Cardinal.{u}, (∀ y ∈ A, p y < d y) ∧
    ∀ x, #{y // y ∈ A ∧ p y < b x} < b x

theorem RouteCuts.mono (h : RouteCuts b d A) (sub : B ⊆ A) : RouteCuts b d B := by
  obtain ⟨p,low,cost⟩ := h
  refine ⟨p,fun y hy => low _ (sub hy),fun x => ?_⟩
  exact (mk_le_mk_of_subset (show {y | y ∈ B ∧ p y < b x} ⊆
    {y | y ∈ A ∧ p y < b x} from fun _ t => ⟨sub t.1,t.2⟩)).trans_lt (cost x)

theorem RouteCuts.union (h : RouteCuts b d A) (h' : RouteCuts b d B)
    (reg : ∀ x, (b x).IsRegular) : RouteCuts b d (A ∪ B) := by
  classical
  obtain ⟨p,low,cost⟩ := h
  obtain ⟨q,low',cost'⟩ := h'
  let f (y) := if y ∈ A then p y else q y
  refine ⟨f,fun y hy => ?_,fun x => ?_⟩
  · unfold f
    split
    · exact low _ ‹_›
    exact low' _ (hy.resolve_left ‹_›)
  have sub : {y | y ∈ A ∪ B ∧ f y < b x} ⊆
      {y | y ∈ A ∧ p y < b x} ∪ {y | y ∈ B ∧ q y < b x} := by
    rintro y ⟨hy,t⟩
    by_cases m : y ∈ A
    · exact Or.inl ⟨m,by simpa only [f,if_pos m] using t⟩
    exact Or.inr ⟨hy.resolve_left m,by simpa only [f,if_neg m] using t⟩
  exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt (reg x).aleph0_le (cost x) (cost' x)))

/-- Raising the selected cuts above the number of alternatives
pays for a union of possibly many schedules. -/
theorem RouteCuts.batch (reg : ∀ x, (b x).IsRegular) {F : J → Set Y}
    (cost : ∀ j, RouteCuts b d (F j)) (cover : A ⊆ ⋃ j, F j)
    (high : ∀ y ∈ A, #J < d y) : RouteCuts b d A := by
  classical
  choose p low light using cost
  choose k hk using fun y : A => mem_iUnion.mp (cover y.property)
  let f (y) := if h : y ∈ A then max #J (p (k ⟨y,h⟩) y) else 0
  refine ⟨f,fun y hy => ?_,fun x => ?_⟩
  · simp only [f,dif_pos hy]
    exact max_lt (high y hy) (low _ _ (hk ⟨y,hy⟩))
  let D := {y | y ∈ A ∧ f y < b x}
  have see (y) (hy : y ∈ D) : #J < b x ∧ ∃ j, y ∈ F j ∧ p j y < b x := by
    have t := hy.2
    simp only [f,dif_pos hy.1,max_lt_iff] at t
    exact ⟨t.1,_,hk ⟨y,hy.1⟩,t.2⟩
  rcases D.eq_empty_or_nonempty with h|⟨y,hy⟩
  · change #D < b x
    rw [h,mk_eq_zero_iff.mpr (by infer_instance)]
    exact (reg x).pos
  have sub : D ⊆ ⋃ j, {y | y ∈ F j ∧ p j y < b x} :=
    fun y h => mem_iUnion.mpr (see y h).2
  exact (mk_le_mk_of_subset sub).trans_lt (mk_iUnion_le_sum_mk.trans_lt
    (sum_lt_of_isRegular (reg x) (see y hy).1 fun j => light j x))

end InfinitaryCombinatorics.PCF
