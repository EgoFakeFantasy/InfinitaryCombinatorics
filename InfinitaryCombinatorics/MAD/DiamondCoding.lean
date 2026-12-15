import InfinitaryCombinatorics.MAD.DiamondWindow

/-!
# Borel verification of the cost map

The cost is total on binary strings. Its value is zero when the
requested bound does not exist. Neither positivity nor almost
disjointness is assumed to be Borel as a predicate of a family.
-/

namespace InfinitaryCombinatorics.MADTheory.Parametrized

open Set
open scoped Classical

section
variable {Z : Type} [MeasurableSpace Z] {T : Type} [Countable T]

private theorem constantTest (p : Prop) : MeasurableSet { _z : Z | p } := by
  by_cases h : p <;> simp [h]

private theorem allTest {p : T → Z → Prop} (h : ∀ t, MeasurableSet {z | p t z}) :
    MeasurableSet {z | ∀ t, p t z} := by
  rw [show {z | ∀ t, p t z} = ⋂ t, {z | p t z} by ext; simp]
  exact MeasurableSet.iInter h

private theorem someTest {p : T → Z → Prop} (h : ∀ t, MeasurableSet {z | p t z}) :
    MeasurableSet {z | ∃ t, p t z} := by
  rw [show {z | ∃ t, p t z} = ⋃ t, {z | p t z} by ext; simp]
  exact MeasurableSet.iUnion h

theorem first_eq (p : ℕ → Prop) (n : ℕ) :
    first p = n ↔ (p n ∧ ∀ m, ¬ p m ∨ n ≤ m) ∨ ((∀ m, ¬ p m) ∧ 0 = n) := by
  by_cases h : ∃ m, p m
  · rw [first,dif_pos h]
    constructor
    · rintro rfl
      exact Or.inl ⟨Nat.find_spec h,fun m => or_iff_not_imp_left.mpr fun hp =>
        Nat.find_min' h (of_not_not hp)⟩
    rintro (⟨pn,minimal⟩ | ⟨none,_⟩)
    · exact le_antisymm (Nat.find_min' h pn)
        ((minimal _).resolve_left (not_not.mpr (Nat.find_spec h)))
    · exact (none _ (Nat.find_spec h)).elim
  have none : ∀ m, ¬ p m := not_exists.mp h
  simp [first,none]

theorem measurable_first {p : Z → ℕ → Prop} (h : ∀ n, MeasurableSet {z | p z n}) :
    Measurable (fun z => first (p z)) := by
  have fiber (n : ℕ) : MeasurableSet {z | first (p z) = n} := by
    simp only [first_eq]
    exact ((h n).inter (allTest fun m => (h m).compl.union (constantTest (n ≤ m)))).union
      ((allTest fun m => (h m).compl).inter (constantTest (0 = n)))
  intro S _
  rw [show (fun z => first (p z)) ⁻¹' S = {z | ∃ n, n ∈ S ∧ first (p z) = n} by ext; simp]
  exact someTest fun n => (constantTest (n ∈ S)).inter (fiber n)

theorem measurable_cost {u : Z → History} {X : Z → Table}
    (hu : ∀ j x, MeasurableSet {z | x ∈ u z j})
    (hx : ∀ n s, MeasurableSet {z | s ∈ X z n}) :
    Measurable (fun z => cost (u z) (X z)) := by
  have hb (k x : ℕ) : MeasurableSet {z | x ∈ ban (u z) k} := by
    simp only [ban,mem_union,mem_Iic,mem_iUnion,mem_Iio,exists_prop]
    exact (constantTest (x ≤ k)).union (someTest fun j =>
      (constantTest (j < k)).inter (hu j x))
  have hf (k n : ℕ) (s : Finset ℕ) : MeasurableSet {z | Free (u z) (X z) k n s} :=
    (hx n s).inter (allTest fun x => (constantTest (x ∉ s)).union (hb k x).compl)
  have hc (k n : ℕ) : MeasurableSet {z | Can (u z) (X z) k n} := someTest (hf k n)
  have hn (k n : ℕ) : MeasurableSet {z | Need (u z) (X z) k n} :=
    (hc k n).inter ((constantTest (n = k)).union (hc (k+1) n).compl)
  refine measurable_pi_lambda _ fun k => measurable_first
    (p := fun z => Pay (u z) (X z) k) fun m => ?_
  exact allTest fun n => (hn k n).compl.union (someTest fun s =>
    (hf k n s).inter (constantTest (∀ x ∈ s, x ≤ m)))

end

variable {A : Set (Set ℕ)}

abbrev Listing (A : Set (Set ℕ)) (i : Index) := ℕ → A ⊕ Iio i

theorem listings (ha : A.Nonempty) (hc : A.Countable) :
    ∃ e : ∀ i : Index, Listing A i, ∀ i, Function.Surjective (e i) := by
  have h (i : Index) : ∃ d : Listing A i, Function.Surjective d := by
    letI : Nonempty A := ha.to_subtype
    letI : Countable A := hc.to_subtype
    letI : Countable (Iio i) := (countable_initial i).to_subtype
    exact exists_surjective_nat (A ⊕ Iio i)
  exact Classical.axiomOfChoice h

def history {i : Index} (d : Listing A i) (v : Iio i → Set ℕ) (j : ℕ) :=
  Sum.elim Subtype.val v (d j)

theorem history_range {i : Index} {d : Listing A i} (h : Function.Surjective d)
    (f : Index → Set ℕ) : range (history d (fun j => f j.val)) = A ∪ f '' Iio i := by
  ext s
  constructor
  · rintro ⟨n,rfl⟩
    unfold history
    cases d n with
    | inl a => exact Or.inl a.property
    | inr j => exact Or.inr ⟨j.val,j.property,rfl⟩
  rintro (m | ⟨j,m,rfl⟩)
  · obtain ⟨n,hn⟩ := h (.inl ⟨s,m⟩)
    exact ⟨n,by rw [history,hn]; rfl⟩
  obtain ⟨n,hn⟩ := h (.inr ⟨j,m⟩)
  exact ⟨n,by rw [history,hn]; rfl⟩

noncomputable def readCost {i : Index} (d : Listing A i) (b : Past i → Bool) : Seq :=
  cost (history d (fun j => {x | b (.inr (j,x)) = true}))
    (fun n => {s | b (.inl (n,s)) = true})

theorem measurable_readCost {i : Index} (d : Listing A i) : Measurable (readCost d) := by
  have bits (t : Past i) : MeasurableSet {b : Past i → Bool | b t = true} :=
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  unfold readCost
  apply measurable_cost
  · intro j x
    unfold history
    cases d j with
    | inl a => exact constantTest (x ∈ a.val)
    | inr r => exact bits (.inr (r,x))
  · exact fun n s => bits (.inl (n,s))

theorem predict_cost {R : Rel} (h : Diamond R) (d : ∀ i : Index, Listing A i) :
    ∃ g : Index → Seq, ∀ (f : Index → Set ℕ) (X : Table),
      ∃ i, R (cost (history (d i) (fun j => f j.val)) X) (g i) := by
  obtain ⟨g,hg⟩ := predict h (fun i => readCost (d i)) (fun i => measurable_readCost _)
  refine ⟨g,fun f X => ?_⟩
  let c : Tag → Bool := Sum.elim (fun t => decide (t.2 ∈ X t.1))
    (fun p => decide (p.2 ∈ f p.1))
  obtain ⟨i,hi⟩ := hg c
  refine ⟨i,?_⟩
  have hs : (fun j : Iio i => {x | c (includeTag i (.inr (j,x))) = true}) =
      fun j => f j.val := by funext j; ext; simp [c,includeTag]
  have hx : (fun n => {s | c (includeTag i (.inl (n,s))) = true}) = X := by
    funext n; ext; simp [c,includeTag]
  unfold readCost at hi
  rw [hs,hx] at hi
  exact hi

end InfinitaryCombinatorics.MADTheory.Parametrized
