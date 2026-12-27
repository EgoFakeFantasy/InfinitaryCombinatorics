import Formalizations.CHBracket.WorldCollapse

/-!
# Reducing hereditary parameters to a single subset of κ

A surjection from κ onto a transitive cover encodes membership by a
binary relation. The pairing test reconstructs that relation, and the
internal partial recursions recover the parameter itself.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

namespace Collapse

theorem decode (u : ℵ₀ < κ) (p : Stage κ → Stage κ → Prop) :
    ∃ A : Z, A ⊆ K κ ∧ ∀ W : World, K κ ∈ W.U → Test.Recognizes W u → A ∈ W.U →
      ∃ R ∈ W.U, ∀ i j : Stage κ, (idx i).pair (idx j) ∈ R ↔ p i j := by
  let D := {v : Stage κ × Stage κ // p v.1 v.2}
  let A := ZFSet.range (fun v : D => idx (codec u v.val))
  let R := ZFSet.range (fun v : D => (idx v.val.1).pair (idx v.val.2))
  have e (i j : Stage κ) : (idx i).pair (idx j) ∈ R ↔ p i j := by
    unfold R
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨v,q⟩
      obtain ⟨a,b⟩ := ZFSet.pair_inj.mp q
      rw [← idx_inj a,← idx_inj b]
      exact v.property
    exact fun t => ⟨⟨(i,j),t⟩,rfl⟩
  have sub : A ⊆ K κ := by
    intro x hx
    obtain ⟨v,rfl⟩ := ZFSet.mem_range.mp hx
    exact entry _
  refine ⟨A,sub,fun W k r a => ⟨R,?_,e⟩⟩
  let t : Test 4 := .exIn 3 (.both (.ranked 4 0 2 1) (.mem 0 3))
  have test (i j : Stage κ) :
      t.eval W (Fin.cons (idx j) (Fin.cons (idx i) ![A,K κ])) ↔ p i j := by
    change (∃ z ∈ K κ, Test.rankPair.eval W ![K κ,z,idx i,idx j] ∧ z ∈ A) ↔ _
    unfold Test.Recognizes at r
    simp only [exK,r,exists_eq_left']
    constructor
    · intro h
      obtain ⟨v,hv⟩ := ZFSet.mem_range.mp h
      have q := (codec u).injective (idx_inj hv)
      exact (show p (i,j).1 (i,j).2 from q ▸ v.property)
    exact fun h => ZFSet.mem_range.mpr ⟨⟨(i,j),h⟩,rfl⟩
  refine World.relation k k t ![A,K κ] (by intro n;fin_cases n <;> [exact a;exact k]) ?_
  intro z
  constructor
  · intro hz
    obtain ⟨v,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,entry v.val.1,_,entry v.val.2,rfl,(test _ _).mpr v.property⟩
  rintro ⟨x,hx,y,hy,rfl,b⟩
  obtain ⟨i,rfl⟩ := entries.mp hx
  obtain ⟨j,rfl⟩ := entries.mp hy
  exact (e i j).mpr ((test _ _).mp b)

theorem encode (u : ℵ₀ < κ) {x : Z} (h : Light κ x) :
    ∃ A : Z, A ⊆ K κ ∧ ∀ W : World, K κ ∈ W.U → Test.Recognizes W u → A ∈ W.U → x ∈ W.U := by
  obtain ⟨s,l,m,trans⟩ := h
  have : Nonempty ↥s := ⟨⟨_,m⟩⟩
  have card : #(ULift.{1} (Stage κ)) = lift.{1} κ := by rw [mk_uLift,Stage,mk_ord_toType]
  obtain ⟨b⟩ := l.trans_eq card.symm
  let d := b.trans Equiv.ulift.toEmbedding
  let g := Function.invFun d
  have onto : Function.Surjective g := (Function.leftInverse_invFun d.injective).surjective
  let f := fun i : Stage κ => (g i).val
  have covers (y) (hy : y ∈ s) : ∃ j, f j = y := by
    obtain ⟨j,q⟩ := onto ⟨y,hy⟩
    exact ⟨j,congrArg Subtype.val q⟩
  obtain ⟨A,a,t⟩ := decode u fun i j => f i ∈ f j
  refine ⟨A,a,fun W k r h => ?_⟩
  obtain ⟨R,b,e⟩ := t W k r h
  have c : Code f R :=
    ⟨fun i y hy => covers y (trans _ (g i).property _ hy),e⟩
  obtain ⟨j,hj⟩ := covers x m
  exact hj ▸ c.inside k b j

end Collapse

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
