import Formalizations.CHBracket.Statement
import InfinitaryCombinatorics.Forcing.CohenBounds
import InfinitaryCombinatorics.Forcing.ContinuumSuccessor

/-!
# The opposite model, in the library's Boolean name semantics

Use the zeroth entry of the row indexed by the sorted pair. The extra
entries allow direct reuse of the library's continuum calculation.
The name of a subset is an arbitrary function into the completion.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.CohenEdges
open Set Cardinal Forcing Forcing.Cohen
noncomputable section

variable {V : Type} [LinearOrder V]
abbrev Conditions (V : Type) := Poset ((V × V) × ℕ)
abbrev B (V : Type) := Algebra (V × V)

def edge (i j : V) : (V × V) × ℕ := ((min i j, max i j), 0)

def paint (i j : V) (k : ℕ) : B V := value (edge i j) k

theorem symmetric (i j : V) : paint i j = paint j i := by
  funext k
  simp only [paint,edge,min_comm i j,max_comm i j]

theorem partition_name : PartitionName (fun e : V × V => paint e.1 e.2) :=
  ⟨fun _ => total _, fun _ => exclusive _⟩

def hit (A : V → B V) (k : ℕ) : B V :=
  ⨆ i, ⨆ j, ⨆ _ : i ≠ j, A i ⊓ A j ⊓ paint i j k

/-- Both endpoints of every edge in the support, plus the marked vertex. -/
def vertices (i : V) (p : Conditions V) : Finset V :=
  insert i (((support p).image fun e => e.1.1) ∪ ((support p).image fun e => e.1.2))

theorem endpoints {i j z : V} {p : Conditions V} (h : edge i j ∈ support p) :
    i ∈ vertices z p ∧ j ∈ vertices z p := by
  have h₁ : min i j ∈ vertices z p := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun e : (V × V) × ℕ => e.1.1) h))
  have h₂ : max i j ∈ vertices z p := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e : (V × V) × ℕ => e.1.2) h))
  rcases le_total i j with h'|h'
  · rw [min_eq_left h'] at h₁
    rw [max_eq_right h'] at h₂
    exact ⟨h₁,h₂⟩
  · rw [min_eq_right h'] at h₁
    rw [max_eq_left h'] at h₂
    exact ⟨h₂,h₁⟩

/-- Passing to an arbitrary common extension may already decide the cross
edge. Use the union of the two graphs before adding that edge. -/
theorem join_fresh {I : Type} {p q : Poset I} (co : Compatible p q)
    {e : I} (hp : e ∉ support p) (hq : e ∉ support q) (k : ℕ) :
    ∃ r, r ≤ p ∧ r ≤ q ∧ cone r ≤ value e k := by
  classical
  obtain ⟨t,tp,tq⟩ := co
  have sub : graph p ∪ graph q ⊆ graph t :=
    Finset.union_subset (stronger.mp tp) (stronger.mp tq)
  let u : Poset I := OrderDual.toDual
    ⟨graph p ∪ graph q, fun i a b ha hb => assigns t i a b (sub ha) (sub hb)⟩
  have hu : e ∉ support u := by
    intro h
    obtain ⟨n,hn⟩ := mem_support.mp h
    rcases Finset.mem_union.mp (show (e,n) ∈ graph p ∪ graph q from hn) with h|h
    · exact hp (mem_support.mpr ⟨n,h⟩)
    · exact hq (mem_support.mpr ⟨n,h⟩)
  obtain ⟨r,ru,hr⟩ := Cohen.add hu k
  exact ⟨r,ru.trans (stronger.mpr Finset.subset_union_left),
    ru.trans (stronger.mpr Finset.subset_union_right),decides hr⟩

/-- The indices are retained, including when several conditions coincide. -/
private theorem two_compatible {I J : Type} {s : Set J} (large : ¬ s.Countable)
    (f : J → Poset I) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Compatible (f i) (f j) := by
  by_contra! h
  have inj : InjOn f s := by
    intro i hi j hj eq
    by_contra ne
    exact h i hi j hj ne ⟨f i,le_rfl,eq.le⟩
  have anti : (f '' s).Pairwise (fun p q => ¬ Compatible p q) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    exact h i hi j hj (fun e => ne (congrArg f e))
  have small := le_aleph0_iff_set_countable.mpr ((knaster I).ccc _ anti)
  rw [mk_image_eq_of_injOn _ _ inj] at small
  exact large (le_aleph0_iff_set_countable.mp small)

theorem cross_edge {s : Set V} (large : ¬ s.Countable) (p : V → Conditions V) (k : ℕ) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ r, r ≤ p i ∧ r ≤ p j ∧ cone r ≤ paint i j k := by
  have size : ℵ₁ ≤ #s := aleph_one_le_iff.mpr (lt_of_not_ge
    fun l => large (le_aleph0_iff_set_countable.mp l))
  obtain ⟨t,sub,root,ht,_,delta⟩ := delta_system size (fun i => vertices i (p i))
  have big : ¬ (t \ (root : Set V)).Countable := by
    intro hs
    have small : t.Countable := (hs.union root.finite_toSet.countable).mono
      (fun i hi => by by_cases hh : i ∈ root; exact Or.inr hh; exact Or.inl ⟨hi,hh⟩)
    exact aleph0_lt_aleph_one.not_ge (ht.ge.trans (le_aleph0_iff_set_countable.mpr small))
  obtain ⟨i,hi,j,hj,ne,co⟩ := two_compatible big p
  refine ⟨i,sub hi.1,j,sub hj.1,ne,join_fresh co ?_ ?_ k⟩
  · intro h
    apply hj.2
    rw [← delta hi.1 hj.1 ne]
    exact ⟨(endpoints (z := i) h).2, Finset.mem_insert_self _ _⟩
  · intro h
    apply hi.2
    rw [← delta hi.1 hj.1 ne]
    exact ⟨Finset.mem_insert_self _ _, (endpoints (z := j) h).1⟩

/-- Where a colour is missed, all the possible members of the name
belong to a single countable ground set. -/
theorem miss_countable (A : V → B V) (k : ℕ) :
    {i | A i ⊓ (hit A k)ᶜ ≠ ⊥}.Countable := by
  classical
  let s := {i | A i ⊓ (hit A k)ᶜ ≠ ⊥}
  by_contra hs
  have ex (i : V) : ∃ p : Conditions V, i ∈ s → cone p ≤ A i ⊓ (hit A k)ᶜ := by
    by_cases h : i ∈ s
    · obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ h
      exact ⟨p,fun _ => hp⟩
    exact ⟨Cohen.empty _,fun hi => (h hi).elim⟩
  choose p hp using ex
  obtain ⟨i,hi,j,hj,ne,r,ri,rj,hc⟩ := cross_edge hs p k
  have li := (cone_mono ri).trans (hp i hi)
  have lj := (cone_mono rj).trans (hp j hj)
  have h : cone r ≤ hit A k := le_iSup_of_le i (le_iSup_of_le j
    (le_iSup_of_le ne (le_inf (le_inf (li.trans inf_le_left) (lj.trans inf_le_left)) hc)))
  exact cone_pos r (bot_unique ((le_inf h (li.trans inf_le_right)).trans (inf_compl_eq_bot).le))

/-- Arbitrary names for ω₁ distinct elements of the set suffice, and only
the hypotheses below the current Boolean condition are used. -/
theorem forces_all (A : V → B V) (b : B V) (w : OmegaOne → V → B V)
    (total : ∀ a, b ≤ ⨆ i, w a i)
    (mem : ∀ a i, b ⊓ w a i ≤ A i)
    (inj : ∀ a a' : OmegaOne, a ≠ a' → ∀ i, b ⊓ w a i ⊓ w a' i = ⊥) :
    b ≤ ⨅ k, hit A k := by
  refine le_iInf fun k => ?_
  let t := b ⊓ (hit A k)ᶜ
  have zero : t = ⊥ := by
    by_contra nz
    let fiber (i : V) := {a : OmegaOne | t ⊓ w a i ≠ ⊥}
    have small (i : V) : (fiber i).Countable := by
      apply le_aleph0_iff_set_countable.mp
      apply lt_aleph_one_iff.mp
      refine (Cohen.ccc ((V × V) × ℕ)).indexed
        (v := fun a : fiber i => t ⊓ w a.val i) (fun a => a.property) ?_
      intro a a' ne
      have hh : t ⊓ w a.val i ≤ b ⊓ w a.val i := inf_le_inf_right _ inf_le_left
      exact bot_unique ((inf_le_inf hh inf_le_right).trans_eq
        (inj a.val a'.val (fun e => ne (Subtype.ext e)) i))
    have cover : (univ : Set OmegaOne) ⊆ ⋃ i ∈ {i | A i ⊓ (hit A k)ᶜ ≠ ⊥}, fiber i := by
      intro a _
      obtain ⟨i,hi⟩ := compatible_piece nz (inf_le_left.trans (total a))
      refine mem_biUnion (show A i ⊓ (hit A k)ᶜ ≠ ⊥ from ?_) (show a ∈ fiber i from hi)
      intro z
      have le : t ⊓ w a i ≤ A i := (inf_le_inf_right _ inf_le_left).trans (mem a i)
      exact hi (bot_unique ((le_inf le (inf_le_left.trans inf_le_right)).trans_eq z))
    have ct := ((miss_countable A k).biUnion (fun i _ => small i)).mono cover
    have bad := le_aleph0_iff_set_countable.mpr ct
    rw [mk_univ,size_one] at bad
    exact aleph0_lt_aleph_one.not_ge bad
  have h := sup_inf_inf_compl (x := b) (y := hit A k)
  exact h.symm.le.trans (sup_le inf_le_right (zero.le.trans bot_le))

theorem cohen_size : #(OmegaTwo × OmegaTwo) = Order.succ ℵ₁ := by
  simpa only [mk_prod,lift_id,size_two] using
    mul_eq_self (aleph0_lt_aleph_one.le.trans (Order.lt_succ (ℵ₁ : Cardinal.{0})).le)

/-- Lower and upper bounds on the continuum for this very same completion. -/
theorem cohen_continuum (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ChainCondition ℵ₁ (B OmegaTwo) ∧
    (∀ i j : OmegaTwo × OmegaTwo, i ≠ j → sameReal (row i) (row j) = ⊥) ∧
    #{v : ℕ → ℕ → B OmegaTwo | PartitionName v} ≤ Order.succ ℵ₁ := by
  have pow : #(OmegaTwo × OmegaTwo) ^ ℵ₀ = #(OmegaTwo × OmegaTwo) := by
    rw [cohen_size, ← ch]
    exact StemIteration.next_continuum
  obtain ⟨lo,hi⟩ := Cohen.continuum ((Order.lt_succ _).le.trans_eq cohen_size.symm) pow
  exact ⟨Cohen.ccc _,lo,hi.trans_eq cohen_size⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.CohenEdges
