import InfinitaryCombinatorics.Forcing.CohenEDTrees
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# The literal binary Cohen poset for tight ED families

Fischer–Switzer, *Tight eventually different families*, Theorem 3.1.
Use the project's natural-valued Cohen poset and its projection onto
the finite conditions whose assigned values lie in {0, 1}. The projected
order is the literal binary order, not an assumption about equivalence
of generic extensions.
-/
namespace InfinitaryCombinatorics.Forcing
open Set MADTheory

/-- A surjective order projection transports the possible-value test.
The countability assertion concerns the tables, not the conditions. -/
theorem EDNames.CountableTables.projection {P Q : Type} [Preorder P] [Preorder Q]
    {π : Q → P} (ct : EDNames.CountableTables (range (cone (P := Q))))
    (proj : IsProjection π) (sur : Function.Surjective π) :
    EDNames.CountableTables (range (cone (P := P))) := by
  intro v
  refine (ct (fun n m => proj.embed (v n m))).mono ?_
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  obtain ⟨q,rfl⟩ := sur p
  refine ⟨_,mem_range_self q,?_⟩
  ext ⟨n,m⟩
  change cone q ⊓ proj.embed (v n m) ≠ ⊥ ↔ cone (π q) ⊓ v n m ≠ ⊥
  apply not_congr
  have e := project_inf_eq_bot proj.embed (a := v n m) (b := cone q)
  rw [proj.project_cone] at e
  exact ⟨fun h => (inf_comm _ _).trans (e.mpr ((inf_comm _ _).trans h)),
    fun h => (inf_comm _ _).trans (e.mp ((inf_comm _ _).trans h))⟩

namespace Cohen
open EDNames

abbrev Bits (I : Type) :=
  {p : Poset I // ∀ i n, (i,n) ∈ graph p → n < 2}

variable {I : Type}

noncomputable def moduloTwo (p : Poset I) : Bits I := by
  classical
  let s := (graph p).image fun z => (z.1,z.2 % 2)
  have bit (i n) : (i,n) ∈ s ↔ ∃ m, (i,m) ∈ graph p ∧ m % 2 = n := by
    simp [s]
  exact ⟨OrderDual.toDual ⟨s,fun i a b ha hb => by
    obtain ⟨n,hn,rfl⟩ := (bit i a).mp ha
    obtain ⟨m,hm,rfl⟩ := (bit i b).mp hb
    rw [assigns p i n m hn hm]⟩,fun i n h => by
      obtain ⟨m,_,rfl⟩ := (bit i n).mp h
      exact Nat.mod_lt _ (by decide)⟩

theorem mem_moduloTwo {p : Poset I} {i : I} {a : ℕ} :
    (i,a) ∈ graph (moduloTwo p).val ↔ ∃ n, (i,n) ∈ graph p ∧ n % 2 = a := by
  classical
  simp [moduloTwo,graph]

theorem onto_bits : Function.Surjective (moduloTwo (I := I)) := by
  intro p
  refine ⟨p.val, Subtype.ext (congrArg OrderDual.toDual (Subtype.ext ?_))⟩
  change graph (moduloTwo p.val).val = graph p.val
  ext ⟨i,n⟩
  rw [mem_moduloTwo]
  constructor
  · rintro ⟨m,hm,rfl⟩
    rwa [Nat.mod_eq_of_lt (p.property _ _ hm)]
  · exact fun hn => ⟨n,hn,Nat.mod_eq_of_lt (p.property _ _ hn)⟩

theorem project_bits : IsProjection (moduloTwo (I := I)) where
  mono := by
    intro p q l
    change (moduloTwo p).val ≤ (moduloTwo q).val
    apply stronger.mpr
    rintro ⟨i,n⟩ h
    obtain ⟨m, hm, e⟩ := mem_moduloTwo.mp h
    exact mem_moduloTwo.mpr ⟨_,stronger.mp l hm,e⟩
  dense p := by
    obtain ⟨q,rfl⟩ := onto_bits p
    exact ⟨q, le_rfl⟩
  lift q p l := by
    classical
    let s := (graph p.val).filter fun z => z.1 ∉ support q
    have f : Functional s := fun i a b ha hb =>
      assigns _ _ _ _ (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    let t : Poset I := OrderDual.toDual ⟨s,f⟩
    have cmp : Compatible t q := by
      apply compatible
      intro i a b ha hb
      exact False.elim ((Finset.mem_filter.mp (show (i,a) ∈ s from ha)).2
        (mem_support.mpr ⟨b,hb⟩))
    obtain ⟨r,rt,rq⟩ := cmp
    refine ⟨r,rq,?_⟩
    change (moduloTwo r).val ≤ p.val
    apply stronger.mpr
    rintro ⟨i,n⟩ h
    by_cases hi : i ∈ support q
    · obtain ⟨m,hm⟩ := mem_support.mp hi
      have mem : (i,m % 2) ∈ graph p.val :=
        stronger.mp (show p.val ≤ (moduloTwo q).val from l) (mem_moduloTwo.mpr ⟨m,hm,rfl⟩)
      exact mem_moduloTwo.mpr ⟨m,stronger.mp rq hm,assigns p.val _ _ _ mem h⟩
    exact mem_moduloTwo.mpr ⟨n,stronger.mp rt (show (i,n) ∈ s from
      Finset.mem_filter.mpr ⟨h,hi⟩), Nat.mod_eq_of_lt (p.property _ _ h)⟩

theorem binary_tables : CountableTables (range (cone (P := Bits I))) :=
  countable_tables.projection project_bits onto_bits

/-- Theorem 3.1 on Fn(κ × ω,2), with one old witness for all trees. -/
theorem add_preserves_tight_ed {κ : Type} {F : Set (ℕ → ℕ)}
    {p : Completion (Bits (κ × ℕ))} (h : TightED F)
    (w : ℕ → List ℕ → Completion (Bits (κ × ℕ)))
    (pos : ∀ i, PositiveTree F p (w i)) :
    ∃ g ∈ F, ∀ i, DiagonalBelow g p (w i) :=
  binary_tables.preserves_tight cone_dense h w pos

end Cohen
end InfinitaryCombinatorics.Forcing
