import Formalizations.CHBracket.NormalTrace

/-!
# Padding an internal short sequence

On indices beyond the original domain use the whole initial ordinal.
The resulting sequence and the intersection of the original entries
belong to the transitive source by collection and separation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace World
variable {W : World} {k : Stage κ} {v : Iio k → Set (Stage κ)}
  (a : K κ ∈ W.U) (m : seq k (subsetCode ∘ v) ∈ W.U)
include a m

theorem sequence_inter :
    subsetCode (⋂ i, v i) ∈ W.U := by
  let q : Test 3 := .allIn 1 (.ex (.both (.edge 4 1 0) (.mem 2 0)))
  refine section_of a q ![idx k,seq k (subsetCode ∘ v)]
    (by intro i;fin_cases i <;> [exact down a (entry k);exact m]) _ ?_
  intro j
  change (∀ z ∈ idx k, ∃ y ∈ W.U, z.pair y ∈ seq k (subsetCode ∘ v) ∧ idx j ∈ y) ↔ _
  rw [mem_iInter]
  constructor
  · intro h i
    obtain ⟨y,_,b,c⟩ := h _ (below.mpr ⟨i,rfl⟩)
    have e : subsetCode (v i) = y := (seq_iff (a := i)).mp b
    exact mem_code.mp (e.symm ▸ c)
  intro h x hx
  obtain ⟨i,rfl⟩ := below.mp hx
  have e := (seq_iff (a := i) (f := subsetCode ∘ v)).mpr rfl
  exact ⟨_,(components m e).2,e,mem_code.mpr (h i)⟩

theorem pad :
    ∃ w, seriesCode w ∈ W.U ∧ (∀ i : Iio k, w i.val = v i) ∧
      ∀ i ≥ k, w i = Set.univ := by
  let G := seq k (subsetCode ∘ v)
  let F := fun x y : Z => x ∈ idx k → ∃ z ∈ W.U, x.pair z ∈ G ∧ y ∈ z
  let R := ZFSet.pairSep F (K κ) (K κ)
  let p : Test 4 := .thenP (.mem 1 2) (.ex (.both (.edge 4 2 0) (.mem 1 0)))
  have r : R ∈ W.U := relation a a p ![idx k,G]
    (by intro i;fin_cases i <;> [exact down a (entry k);exact m]) (fun _ => ZFSet.mem_pairSep)
  have e (i j : Stage κ) : rowOf R i j ↔ F (idx i) (idx j) := by
    rw [rowOf,ZFSet.mem_pairSep]
    constructor
    · rintro ⟨_,_,_,_,eq,t⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact t
    exact fun t => ⟨_,entry i,_,entry j,rfl,t⟩
  refine ⟨fun i => {j | rowOf R i j},series a a r id (fun _ => entries),?_,?_⟩
  · intro i
    ext j
    change rowOf R i.val j ↔ _
    rw [e]
    constructor
    · intro t
      obtain ⟨y,_,b,c⟩ := t ((idx_lt _ _).mpr i.property)
      have d : subsetCode (v i) = y := (seq_iff (a := i)).mp b
      exact mem_code.mp (d.symm ▸ c)
    intro t _
    have g := (seq_iff (a := i) (f := subsetCode ∘ v)).mpr rfl
    exact ⟨_,(components m g).2,g,mem_code.mpr t⟩
  intro i l
  ext j
  exact iff_of_true ((e i j).mpr fun z => (l.not_gt ((idx_lt _ _).mp z)).elim) (mem_univ _)

end World

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
