import Formalizations.CHBracket.Decide
import Formalizations.CHBracket.Recursion
import InfinitaryCombinatorics.Forcing.ProductProjection
import InfinitaryCombinatorics.Forcing.Counting

/-!
# Collapsing the ground continuum before adding the edge colours

Use countable partial functions on the first uncountable ordinal.
Every countable chain has a lower bound by union, and the cardinal
of the whole forcing is at most the ground continuum.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

abbrev RealBits := ℕ → Bool
abbrev Entry := OmegaOne × RealBits

structure Closed where
  graph : Set Entry
  small : graph.Countable
  single : ∀ i x y, (i,x) ∈ graph → (i,y) ∈ graph → x = y

instance : Preorder Closed where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ l k := k.trans l

instance : Nonempty Closed := ⟨⟨∅,countable_empty,by simp⟩⟩

theorem size_bits : #RealBits = 𝔠 := by
  rw [mk_arrow,lift_id,lift_id,mk_nat,mk_bool,two_power_aleph0]

theorem size_closed : #Closed ≤ 𝔠 := by
  let code (p : Closed) := insert (none : Option Entry) (some '' p.graph)
  have ex (p) : ∃ f : ℕ → Option Entry, code p = range f :=
    ((p.small.image some).insert none).exists_eq_range (insert_nonempty _ _)
  choose f hf using ex
  have inj : Function.Injective f := by
    intro p q e
    have eq : code p = code q := by rw [hf,e,hf q]
    have same : p.graph = q.graph := by
      ext i
      simpa [code] using Set.ext_iff.mp eq (some i)
    cases p; cases q; congr
  refine (mk_le_of_injective inj).trans (count_sequences ?_ continuum_power_aleph0)
  rw [mk_option,mk_prod,lift_id,lift_id,size_one,size_bits]
  exact (add_le_add ((mul_le_mul_left aleph_one_le_continuum _).trans_eq
    (mul_eq_self aleph0_lt_continuum.le)) (one_le_aleph0.trans aleph0_lt_continuum.le)).trans_eq
      (add_eq_self aleph0_lt_continuum.le)

theorem lower {I : Type} [Countable I] [LinearOrder I] (p : Closed) (u : I → Closed)
    (sub : ∀ i, u i ≤ p) (dec : Antitone u) : ∃ q ≤ p, ∀ i, q ≤ u i := by
  by_cases h : Nonempty I
  · have all : ∀ i x y, (i,x) ∈ ⋃ j, (u j).graph → (i,y) ∈ ⋃ j, (u j).graph → x = y := by
      intro i x y a b
      obtain ⟨j,hj⟩ := mem_iUnion.mp a
      obtain ⟨k,hk⟩ := mem_iUnion.mp b
      exact (u (max j k)).single _ _ _ (dec (le_max_left _ _) hj) (dec (le_max_right _ _) hk)
    refine ⟨⟨_,countable_iUnion (fun i => (u i).small),all⟩,?_,fun i => subset_iUnion (fun j => (u j).graph) i⟩
    exact Subset.trans (sub h.some : p.graph ⊆ (u h.some).graph) (subset_iUnion (fun j => (u j).graph) h.some)
  exact ⟨p,le_rfl,fun i => (h ⟨i⟩).elim⟩

theorem add (p : Closed) (i : OmegaOne) (x : RealBits) (free : ∀ y, (i,y) ∉ p.graph) :
    ∃ q ≤ p, (i,x) ∈ q.graph := by
  refine ⟨⟨insert (i,x) p.graph,p.small.insert _,?_⟩,subset_insert _ _,mem_insert _ _⟩
  intro j y z hy hz
  simp only [mem_insert_iff,Prod.mk.injEq] at hy hz
  rcases hy with ⟨rfl,rfl⟩ | h
  · exact hz.elim And.right (fun a => (free _ a).elim) |>.symm
  rcases hz with ⟨rfl,rfl⟩ | k
  · exact (free _ h).elim
  exact p.single _ _ _ h k

def slot (ν : OmegaOne) (x : RealBits) : Completion Closed :=
  certified fun p => (ν,x) ∈ p.graph

theorem slot_name : PartitionName slot := by
  refine certified_partition (D := fun (ν : OmegaOne) (x : RealBits) (p : Closed) => (ν,x) ∈ p.graph)
    ?_ (fun _ _ p q l h => (show p.graph ⊆ q.graph from l) h) (fun i x y p => p.single i x y)
  intro ν p
  by_cases h : ∃ x, (ν,x) ∈ p.graph
  · exact ⟨p,le_rfl,h⟩
  obtain ⟨q,l,k⟩ := add p ν default (not_exists.mp h)
  exact ⟨q,l,_,k⟩

theorem slot_onto (x : RealBits) : (⨆ ν, slot ν x) = ⊤ := by
  refine top_unique (order_on_cones fun p _ => cone_le_iSup_iff.mpr fun r _ => ?_)
  obtain ⟨ν,away⟩ : ∃ ν : OmegaOne, ν ∉ Prod.fst '' r.graph := by
    by_contra! h
    have ct := (r.small.image Prod.fst).mono (show Set.univ ⊆ Prod.fst '' r.graph from fun i _ => h i)
    exact aleph0_lt_aleph_one.not_ge (size_one.ge.trans ((mk_univ (α := OmegaOne)).ge.trans
      (le_aleph0_iff_set_countable.mpr ct)))
  obtain ⟨q,l,k⟩ := add r ν x (fun y h => away ⟨_,h,rfl⟩)
  exact ⟨q,l,ν,certify (D := fun p : Closed => (ν,x) ∈ p.graph) k⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
