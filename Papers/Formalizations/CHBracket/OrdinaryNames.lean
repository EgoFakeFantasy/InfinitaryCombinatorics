import Formalizations.CHBracket.GroundGeneric

/-!
# Boolean trees and ordinary forcing names

The ground code discards zero weights. Conversely every set gives a
tree by reading its labelled ordered pairs. Recoding a Boolean tree in
this way leaves it equal with Boolean value one.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}

def ordinary : Name A → 𝕍
  | .mk I f w => ZFSet.range fun i : {i : I // w i ≠ ⊥} =>
      ZFSet.pair (ordinary (f i.val)) (labels A (w i.val))

theorem ordinary_iff (x : Name A) (z : 𝕍) : z ∈ ordinary x ↔
    ∃ i, x.weight i ≠ ⊥ ∧ z = ZFSet.pair (ordinary (x.child i)) (labels A (x.weight i)) := by
  cases x
  rw [ordinary,ZFSet.mem_range]
  exact ⟨fun ⟨i,t⟩ => ⟨i.val,i.property,t.symm⟩,fun ⟨i,t,e⟩ => ⟨⟨i,t⟩,e.symm⟩⟩

theorem ordinary_pair (x : Name A) (y : 𝕍) (a : A) :
    ZFSet.pair y (labels A a) ∈ ordinary x ↔
      ∃ i, x.weight i ≠ ⊥ ∧ y = ordinary (x.child i) ∧ a = x.weight i := by
  simp only [ordinary_iff,ZFSet.pair_inj,(labels A).injective.eq_iff]

abbrev Edges (A : Type) (x : 𝕍) :=
  {p : ↥x.sUnion.sUnion × A // ZFSet.pair p.1.val (labels A p.2) ∈ x}

def edgeNode (A : Type) (x : 𝕍) (r : ∀ y, Child y x → Name A) : Name A :=
  .mk (Shrink.{0} (Edges A x))
    (fun i => let p := (equivShrink (Edges A x)).symm i
              r p.val.1.val ⟨_,p.property⟩)
    (fun i => ((equivShrink (Edges A x)).symm i).val.2)

def tree (A : Type) : 𝕍 → Name A := wf.fix (C := fun _ => Name A) (edgeNode A)

theorem tree_eq (A : Type) (x : 𝕍) :
    tree A x = edgeNode A x (fun y _ => tree A y) := wf.fix_eq _ _

omit [CompleteBooleanAlgebra A] in
theorem tree_iff (x : 𝕍) (y : Name A) (a : A) :
    (∃ i, (tree A x).child i = y ∧ (tree A x).weight i = a) ↔
      ∃ z, ZFSet.pair z (labels A a) ∈ x ∧ tree A z = y := by
  rw [tree_eq A x,edgeNode]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,((equivShrink.{0} (Edges A x)).symm i).property,rfl⟩
  rintro ⟨z,h,rfl⟩
  let p : Edges A x := ⟨(⟨z,(World.projections h).1⟩,a),h⟩
  exact ⟨equivShrink.{0} _ p,by simp [Name.child,p],by simp [Name.weight,p]⟩

theorem recode (x : Name A) : Name.eqv x (tree A (ordinary x)) = ⊤ := by
  induction x with
  | mk I f w ih =>
    let x := Name.mk I f w
    let y := tree A (ordinary x)
    rw [Name.eqv_mk]
    apply top_unique
    apply le_inf
    · refine le_iInf fun i => le_himp_iff.mpr ?_
      rw [top_inf_eq]
      by_cases h : w i = ⊥
      · rw [h];exact bot_le
      have t := (ordinary_pair x _ _).mpr ⟨i,h,rfl,rfl⟩
      obtain ⟨j,u,v⟩ := (tree_iff _ _ (w i)).mpr ⟨_,t,rfl⟩
      refine le_iSup_of_le j ?_
      change w i ≤ y.weight j ⊓ Name.eqv (f i) (y.child j)
      rw [show y.weight j = w i from v,
        show y.child j = tree A (ordinary (f i)) from u,ih,inf_top_eq]
    refine le_iInf fun j => le_himp_iff.mpr ?_
    rw [top_inf_eq]
    obtain ⟨z,t,u⟩ := (tree_iff _ (y.child j) (y.weight j)).mp ⟨j,rfl,rfl⟩
    obtain ⟨i,_,rfl,v⟩ := (ordinary_pair x _ _).mp t
    refine le_iSup_of_le i ?_
    change y.weight j ≤ w i ⊓ Name.eqv (f i) (y.child j)
    rw [v,← u,show Name.eqv (f i) (tree A (ordinary (x.child i))) = ⊤ from ih i,
      inf_top_eq]
    exact le_rfl

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
