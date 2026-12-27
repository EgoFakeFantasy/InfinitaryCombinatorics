import Formalizations.CHBracket.FirstFactor

/-!
# Predecessors of the second index

A representative for a predecessor takes its values below κ almost
everywhere. Replace the exceptional values by one old index. The
resulting graph lies in the first ultrapower and therefore also in
the original source. This calculation uses equality of power sets,
not completeness for arbitrary external κ-sequences.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ)

theorem below_base (a : S.T) :
    S.collapse a ∈ S.j (K κ) ↔ ∀ᶠ i in S.U, (a.f i).val ∈ K κ := by
  rw [S.j_val ⟨_,S.k⟩,S.collapse_mem]
  rfl

theorem old_graph {a : S.T} (h : S.collapse a ∈ S.j (K κ)) :
    ∃ f : Stage κ → Stage κ, graph f ∈ S.W.U ∧ ∀ᶠ i in S.U, (a.f i).val = idx (f i) := by
  have m := (S.below_base a).mp h
  obtain ⟨k,_⟩ := m.exists
  let f := fun i => if t : ∃ j : Stage κ, idx j = (a.f i).val then t.choose else k
  have val (i : Stage κ) (b : (a.f i).val ∈ K κ) : idx (f i) = (a.f i).val := by
    rw [show f i = (entries.mp b).choose from dite_eq_left (entries.mp b)]
    exact (entries.mp b).choose_spec
  refine ⟨f,?_,m.mono fun i b => (val i b).symm⟩
  let p : Test 5 := .either (.edge 2 1 0) (.both (.neg (.exIn 3 (.edge 3 2 0))) (.eq 4 0))
  refine World.graph_of S.k p ![a.code,K κ,idx k]
    (by intro i;fin_cases i <;> [exact a.graph;exact S.k;exact S.seed.src k]) _ ?_
  intro i j
  change ((idx i).pair (idx j) ∈ a.code ∨
    (¬ ∃ z ∈ K κ, (idx i).pair z ∈ a.code) ∧ idx k = idx j) ↔ _
  simp only [Rep.code,graphOn_iff,idx_inj.eq_iff]
  rw [show (∃ z ∈ K κ, (a.f i).val = z) ↔ (a.f i).val ∈ K κ from
    ⟨fun ⟨_,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩]
  by_cases u : (a.f i).val ∈ K κ
  · rw [or_iff_left (fun t => t.1 u),← val i u,idx_inj.eq_iff]
  have n : (a.f i).val ≠ idx j := fun e => u (e.symm ▸ entry _)
  rw [or_iff_right n,and_iff_right u,show f i = k from dite_eq_right (mt entries.mpr u)]

variable (g : S.Listed)

theorem in_second_index {x : Z} (a : x ∈ S.j (K κ)) :
    S.factor g x ∈ (S.second g).j (K κ) := by
  obtain ⟨f,rfl⟩ := S.elems.mp (World.down (S.maps S.k) a)
  rw [S.factor_at]
  apply ((S.second g).below_base (S.left f)).mpr
  refine ((S.below_base f).mp a).mono fun i u => ?_
  change S.j (f.f i).val ∈ K κ
  rwa [S.fixes u]

theorem second_index_range (x : Z) :
    x ∈ (S.second g).j (K κ) ↔ ∃ z ∈ S.j (K κ), S.factor g z = x := by
  refine ⟨fun h => ?_,fun ⟨_,a,e⟩ => e ▸ S.in_second_index g a⟩
  obtain ⟨b,rfl⟩ := (S.second g).elems.mp (World.down ((S.second g).maps S.xbase) h)
  obtain ⟨f,m,t⟩ := (S.second g).old_graph h
  let a : S.T := ⟨fun i => DefRel.input S.k (f i),S.graphBack g m⟩
  refine ⟨S.collapse a,(S.below_base a).mpr (Eventually.of_forall fun _ => entry _),?_⟩
  rw [S.factor_at]
  exact (S.second g).congruent
    (t.mono fun i e => Subtype.ext ((S.fixed (f i)).trans e.symm))

theorem image_ordinal : (S.j (K κ)).IsOrdinal :=
  (Matching.ordinal_iff _ (S.j (K κ)) (S.j (K κ)) S.world).mp
    ((S.embedding.iff Matching.ordinal ![K κ,K κ,K κ]
      (by intro i;fin_cases i <;> exact S.k)).mp
        ((Matching.ordinal_iff _ _ _ S.W).mpr (ZFSet.isOrdinal_toZFSet κ.ord)))

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
