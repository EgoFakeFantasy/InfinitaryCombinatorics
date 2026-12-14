import InfinitaryCombinatorics.MAD.PlusCut
import InfinitaryCombinatorics.MAD.StrongKatetov

/-!
# Paying for marked batches on the limit path

A batch can have countably many keys. One cannot infer that a whole
member follows a single one of them. Diagonalize past the countably
many obstruction sides first; only then use the marking property of
the batch on the remaining infinite subset.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
open Set Cardinal Invariants WeakTower

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {U : Set (Set ℕ)} {a : Set ℕ}

private theorem escape_countable {ι : Type} [Countable ι] (F : ι → Set ℕ)
    (h : ∀ i, F i ∈ U) (ha : ¬ InIdeal U a) :
    ∃ b ⊆ a, b.Infinite ∧ ∀ i, (b ∩ F i).Finite := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let K (n : ℕ) := F '' (e ⁻¹' Iio n)
  let Y (n : ℕ) := a \ ⋃ c ∈ K n, c
  have ant : Antitone Y := by
    intro m n l x hx
    refine ⟨hx.1,fun h => hx.2 ?_⟩
    obtain ⟨_,⟨i,hi,rfl⟩,hc⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨F i,⟨i,(show e i < m from hi).trans_le l,rfl⟩,hc⟩
  have inf (n) : (Y n).Infinite := fun fin => ha
    ⟨K n,((finite_lt_nat n).preimage he.injOn).image F,
      by rintro _ ⟨i,_,rfl⟩; exact h i,fin⟩
  obtain ⟨b,bi,hb⟩ := diagonal_infinite ant inf
  have fi : (b \ a).Finite := (hb 0).subset fun _ hx => ⟨hx.1,fun l => hx.2 l.1⟩
  refine ⟨b \ (b \ a),?_,bi.diff fi,fun i => ?_⟩
  · exact fun _ hx => Classical.byContradiction fun h => hx.2 ⟨hx.1,h⟩
  exact (hb (e i + 1)).subset fun _ hx =>
    ⟨hx.1.1,fun h => h.2 (mem_iUnion₂.mpr ⟨_,⟨i,Nat.lt_succ_self _,rfl⟩,hx.2⟩)⟩

theorem batch_small {u : Batch X} (ha : a ∈ u.members)
    (paid : ∀ l ∈ u.keys, ∃ b ∈ U, ∀ y, Follows X l y → AlmostSubset y b) :
    InIdeal U a := by
  classical
  by_contra h
  haveI := u.small.to_subtype
  choose F hF follows using fun i : u.keys => paid i.val i.property
  obtain ⟨b,bs,bi,bf⟩ := escape_countable F hF h
  obtain ⟨z,zs,zi,l,hl,hz⟩ := u.marked a ha b bs bi
  let i : u.keys := ⟨l,hl⟩
  apply zi
  apply ((bf i).union (follows i z hz)).subset
  intro x hx
  by_cases e : x ∈ F i
  · exact Or.inl ⟨zs hx,e⟩
  exact Or.inr ⟨hx,e⟩

/-- An old word which does not become shorter while still compatible
must disagree with the path at an earlier coordinate. -/
theorem pay_all (W : ℕ → Word)
    (free : ∀ l ∈ WeakTower.labels M, ∃ n, ¬ Compatible l (W n) ∨ l.stop < (W n).stop)
    (a) (ha : a ∈ family D M) : InIdeal (⋃ n, tests D M (W n)) a := by
  classical
  rcases ha with h|h
  · exact inIdeal_of_mem (mem_iUnion.mpr ⟨0,Or.inl (Or.inl h)⟩)
  obtain ⟨u,hu,ha⟩ := mem_iUnion₂.mp h
  by_cases e : ∃ n, a ∈ early D M (W n)
  · obtain ⟨n,hn⟩ := e
    exact inIdeal_of_mem (mem_iUnion.mpr ⟨n,Or.inl hn⟩)
  apply batch_small ha
  intro l hl
  obtain ⟨n,hn⟩ := free l (mem_iUnion₂.mpr ⟨u,hu,hl⟩)
  have bad : ¬ Compatible l (W n) := by
    intro c
    exact e ⟨n,Or.inr (mem_iUnion₂.mpr ⟨u,⟨hu,l,hl,c,hn.resolve_left (not_not.mpr c)⟩,ha⟩)⟩
  unfold Compatible at bad
  push Not at bad
  obtain ⟨i,hi,hj,ne⟩ := bad
  have eq : (!((W n).bit i)) = l.bit i := by
    revert ne
    cases (W n).bit i <;> cases l.bit i <;> simp
  refine ⟨side (X i) (l.bit i),mem_iUnion.mpr ⟨n,Or.inr ⟨⟨i,hj⟩,?_⟩⟩,
    fun _ hy => hy _ hi⟩
  exact congrArg (side (X i)) eq

theorem lift_to_finite_stage {V : ℕ → Set (Set ℕ)} (hV : Monotone V)
    (pay : ∀ a ∈ U, InIdeal (⋃ n, V n) a) {s : Set ℕ} (hs : InIdeal U s) :
    ∃ n, InIdeal (V n) s := by
  have h : InIdeal (⋃ n, V n) (id '' s) := hs.image (fun a ha => by
    rw [image_id]
    exact pay a ha)
  rw [image_id] at h
  obtain ⟨F,fin,sub,cov⟩ := h
  have k : ∃ n, F ⊆ V n := by
    clear cov
    induction F,fin using Set.Finite.induction_on with
    | empty => exact ⟨0,empty_subset _⟩
    | @insert x F _ _ ih =>
      obtain ⟨n,hx⟩ := mem_iUnion.mp (sub (mem_insert _ _))
      obtain ⟨m,hm⟩ := ih ((subset_insert _ _).trans sub)
      exact ⟨max n m,insert_subset (hV (le_max_left _ _) hx)
        (hm.trans (hV (le_max_right _ _)))⟩
  obtain ⟨n,l⟩ := k
  exact ⟨n,F,fin,l,cov⟩

end InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
