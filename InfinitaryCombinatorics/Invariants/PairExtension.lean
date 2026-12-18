import InfinitaryCombinatorics.Invariants.PairConstraints

/-!
# Amalgamating a finite diagram of labelled pairs

The row at the largest requested index already knows all earlier
labels. The new column is uniquely specified on the selected markers.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

namespace PairConstraint
variable {A J : Type} [LinearOrder A] [OrderTop A] [LinearOrder J]

theorem extend (u : Finset J) (a : J → A) (v : J → State A) (b : A)
    (r : J → J → A) (c : J → A)
    (data : ∀ i ∈ u, Valid (a i) (v i) ∧ a i < b ∧ b ≤ c i)
    (edges : ∀ i ∈ u, ∀ j ∈ u, i < j →
      a i < a j ∧ Extends (a i) (a j) (r i j) (v i) (v j) ∧ b ≤ r i j) :
    ∃ w, Valid b w ∧ ∀ i ∈ u, Extends (a i) b (c i) (v i) w := by
  classical
  by_cases h : u.Nonempty
  case neg =>
    exact ⟨(fun _ => b,fun _ _ => ⊤),⟨fun _ => le_rfl,rfl,le_rfl,fun _ _ _ _ => le_top⟩,
      fun i hi => (h ⟨i,hi⟩).elim⟩
  let m := u.max' h
  have hm : m ∈ u := u.max'_mem h
  have last (i) (hi : i ∈ u) : a i ≤ a m ∧ (v i).1 ≤ (v m).1 ∧
      (∀ x y, x < y → y ≤ a i → (v m).2 x y = (v i).2 x y) ∧ (v m).1 (a i) = a m := by
    rcases (show i ≤ m from Finset.le_max' _ _ hi).eq_or_lt with e|lt
    · subst i
      exact ⟨le_rfl,le_rfl,fun _ _ _ _ => rfl,(data m hm).1.marked⟩
    obtain ⟨al,e,_⟩ := edges i hi m hm lt
    exact ⟨al.le,e.raises,e.keeps,e.old⟩
  have reflect (i) (hi : i ∈ u) (j) (hj : j ∈ u) (lt : a i < a j) : i < j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · exact (lt_irrefl _ lt).elim
    exact (lt.asymm (edges j hj i hi h).1).elim
  have col (x : A) : ∃ y, b ≤ y ∧ ∀ i ∈ u, a i = x → y = c i := by
    by_cases hx : x ∈ a '' (u : Set J)
    · obtain ⟨i,hi,rfl⟩ := hx
      refine ⟨c i,(data i hi).2.2,fun j hj e => congrArg c ?_⟩
      rcases lt_trichotomy i j with h|h|h
      · exact ((edges i hi j hj h).1.ne e.symm).elim
      · exact h
      exact ((edges j hj i hi h).1.ne e).elim
    exact ⟨b,le_rfl,fun i hi e => (hx ⟨i,hi,e⟩).elim⟩
  choose g big label using col
  have ok : ∀ x ∈ a '' (u : Set J), ∀ y ∈ a '' (u : Set J),
      x < y → b ≤ (v m).2 x y := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ lt
    obtain ⟨_,link,le⟩ := edges i hi j hj (reflect i hi j hj lt)
    rw [(last j hj).2.2.1 _ _ lt le_rfl,link.label]
    exact le
  obtain ⟨w,valid,up,keeps,old,new⟩ := raise (data m hm).1 (data m hm).2.1 (a '' (u : Set J))
    (forall_mem_image.mpr fun i hi => (last i hi).2.2.2) ok g big
  refine ⟨w,valid,fun i hi => ?_⟩
  obtain ⟨le,lo,eq,_⟩ := last i hi
  exact ⟨lo.trans up,fun x y xy yi => (keeps x y xy (yi.trans le)).trans (eq x y xy yi),
    old _ (mem_image_of_mem a hi),(new _).trans (label _ i hi rfl)⟩

end PairConstraint

end FiniteSelection
end InfinitaryCombinatorics.Invariants
