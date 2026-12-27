import Formalizations.CHBracket.Matching

/-!
# Well-orders in H(θ) and in the collapsed source

The initial ordinal of an element's cardinality and a corresponding
enumeration have hereditary size less than θ. Transfer the existence
of their graphs as a single assertion, then read the bounded tests
in the transitive collapse.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

theorem HLevel.orders {θ : Cardinal.{0}} {V : World} (l : HLevel θ V)
    (u : ℵ₀ < θ) : V.hasWellOrders := by
  intro x h
  obtain ⟨c,b,s,m,t,z⟩ := (l _).mp h
  let d := max c ℵ₀
  have lt : d < θ := max_lt b u
  have a : ℵ₀ ≤ d := le_max_right _ _
  have q : Light d x := ⟨s,m.trans (lift_le.mpr (le_max_left _ _)),t,z⟩
  let α := x.card.ord
  have r : Light d α.toZFSet := light_ord a ((card_ord _).trans_le q.card)
  have eq : #(↥α.toZFSet) = #(↥x) := by
    rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,Ordinal.card_toZFSet]
    simp only [α,card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  exact ⟨α,(l _).mpr ⟨_,lt,r⟩,e,(l _).mpr ⟨_,lt,light_range a r.size fun i =>
    (r.down i.property).pair a (q.down (e i).property)⟩⟩

namespace Matching

def ordinal : Test 3 :=
  .both (.allIn 1 (.allIn 0 (.mem 0 3)))
    (.allIn 1 (.allIn 0 (.allIn 0 (.mem 0 2))))

theorem ordinal_iff (A B G : Z) (W : World) :
    ordinal.eval W ![G,A,B] ↔ A.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change ((∀ i ∈ A, ∀ z ∈ i, z ∈ A) ∧ ∀ i ∈ A, ∀ j ∈ i, ∀ z ∈ j, z ∈ i) ↔ _
  exact ⟨fun t => ⟨fun i h _ m => t.1 i h _ m,fun i h j b _ a => t.2 _ h _ b _ a⟩,
    fun t => ⟨fun i h _ m => t.1 i h m,fun i h j b _ a => t.2 _ h _ b a⟩⟩

def listed : Test 1 := .ex (.ex (.both ordinal test))

theorem listed_iff {W : World} {x : Z} (h : x ∈ W.U) :
    listed.eval W ![x] ↔
      ∃ α : Ordinal.{0}, α.toZFSet ∈ W.U ∧ ∃ e : ↥α.toZFSet ≃ ↥x, table e ∈ W.U := by
  change (∃ A ∈ W.U, ∃ G ∈ W.U, ordinal.eval W ![G,A,x] ∧ Exact A x G) ↔ _
  constructor
  · rintro ⟨A,a,G,g,o,t⟩
    have eq := ((ordinal_iff A x G W).mp o).toZFSet_rank_eq
    refine ⟨A.rank,?_⟩
    rw [eq]
    exact ⟨a,t.chart a h g⟩
  rintro ⟨α,b,e,g⟩
  exact ⟨_,b,_,g,(ordinal_iff _ _ _ _).mpr (ZFSet.isOrdinal_toZFSet _),exact_table e⟩

end Matching

theorem Elementary.orders {V W : World} (e : Elementary W V) (v : V.hasWellOrders) :
    W.hasWellOrders := by
  intro x h
  have test := e.iff Matching.listed ![x] (by intro i;fin_cases i;exact h)
  have eq : e.j ∘ ![x] = ![e.j x] := by funext i; fin_cases i; rfl
  rw [eq] at test
  exact (Matching.listed_iff h).mp (test.mpr ((Matching.listed_iff (e.maps h)).mpr
    (v _ (e.maps h))))

theorem Part.size {V : World} (M : Part V) : M.W.U.card = M.X.card := by
  have t : #(↥M.W.U) = #(↥M.X) := Cardinal.eq.mpr ⟨M.bijection.symm⟩
  rwa [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,Cardinal.lift_inj] at t

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
