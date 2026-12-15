import InfinitaryCombinatorics.MAD.KatetovIncomparable

/-!
# Successor-long antichains from simultaneous incomparability

Iterate the two-sided diagonal at every initial segment of 𝔠⁺. This
corollary does not place the antichain below an arbitrary common target.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

/-- One fixed countable seed can be preserved by all members of the antichain. -/
theorem katetov_antichain_extension {D : Set (Set ℕ)}
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable) :
    ∃ E : Set (Set (Set ℕ)), #E = Order.succ 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ A ∈ E, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  classical
  let I := (Order.succ 𝔠).ord.ToType
  let Good := {A : Set (Set ℕ) // D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠}
  have step (i : I) (v : ∀ j : I, j < i → Good) :
      ∃ A : Good, ∀ j (h : j < i), KatetovIncomparable A.val (v j h).val := by
    have hi : #(Iio i) ≤ 𝔠 := Order.lt_succ_iff.mp (lt_ord.mp (Ordinal.typein_lt_self i))
    obtain ⟨A,d,w,c,m,e,g⟩ :=
      incomparable_extension hsb ha hc (fun j : Iio i => (v j.val j.property).val)
        hi (fun j => (v j.val j.property).property.2.2.2.1)
    exact ⟨⟨A,d,w,c,m,e⟩,fun j h => g ⟨j,h⟩⟩
  let F : I → Good := wellFounded_lt.fix fun i v => (step i v).choose
  let f (i) := (F i).val
  have left (i j : I) (h : j < i) : KatetovIncomparable (f i) (f j) := by
    have e : F i = (step i (fun k _ => F k)).choose := WellFounded.fix_eq _ _ _
    change KatetovIncomparable (F i).val (F j).val
    rw [e]
    exact (step i (fun k _ => F k)).choose_spec j h
  have pw : Pairwise (fun i j => KatetovIncomparable (f i) (f j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with l | l
    · exact ⟨(left j i l).2,(left j i l).1⟩
    exact left i j l
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    apply (pw h).1
    rw [e]
    exact Katetov.refl _
  refine ⟨range f,(mk_range_eq f inj).trans (mk_ord_toType _),?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact pw (fun e => ne (congrArg f e))
  rintro _ ⟨i,rfl⟩
  exact (F i).property

theorem katetov_antichain_of_s_le_b (hsb : R0.splittingNumber ≤ boundingNumber) :
    ∃ E : Set (Set (Set ℕ)), #E = Order.succ 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ A ∈ E, MAD A ∧ #A = 𝔠 := by
  obtain ⟨D,h,c⟩ := countable_seed
  obtain ⟨E,e,p,s⟩ := katetov_antichain_extension hsb h c
  exact ⟨E,e,p,fun A m => (s A m).2.2.2⟩

end InfinitaryCombinatorics.MADTheory
