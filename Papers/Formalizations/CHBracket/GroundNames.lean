import Formalizations.CHBracket.CountableGround

/-!
# Checked ground sets and a rank bound for names

Forgetting the weights gives an ordinary set. This operation is a left
inverse on checked names and its rank decreases at every child.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open InfinitaryCombinatorics.Forcing.Boolean
variable {A : Type}

def shape : Name A → 𝕍
  | .mk _ f _ => ZFSet.range (fun i => shape (f i))

theorem shape_child (x : Name A) (i : x.idx) : shape (x.child i) ∈ shape x := by
  cases x
  exact ZFSet.mem_range.mpr ⟨i,rfl⟩

def height (x : Name A) := (shape x).rank.toZFSet

theorem height_child (x : Name A) (i : x.idx) : height (x.child i) ∈ height x :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem (shape_child x i))

def node (A : Type) [CompleteBooleanAlgebra A] (x : 𝕍) (f : ∀ y, y ∈ x → Name A) :
    Name A :=
  .mk (Shrink.{0} ↥x) (fun i =>
    f ((equivShrink ↥x).symm i).val ((equivShrink ↥x).symm i).property) (fun _ => ⊤)

def checked (A : Type) [CompleteBooleanAlgebra A] : 𝕍 → Name A :=
  ZFSet.mem_wf.fix (C := fun _ => Name A) (node A)

theorem checked_eq (A : Type) [CompleteBooleanAlgebra A] (x : 𝕍) :
    checked A x = node A x (fun y _ => checked A y) := ZFSet.mem_wf.fix_eq _ _

theorem shape_checked (A : Type) [CompleteBooleanAlgebra A] (x : 𝕍) :
    shape (checked A x) = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [checked_eq A x,node,shape,ZFSet.mem_range]
    simp only [ih _ ((equivShrink.{0} ↥x).symm _).property]
    exact ⟨fun ⟨i,h⟩ => h ▸ ((equivShrink.{0} ↥x).symm i).property,
      fun k => ⟨equivShrink.{0} ↥x ⟨z,k⟩,by simp⟩⟩

theorem checked_children (A : Type) [CompleteBooleanAlgebra A] (x : 𝕍) :
    (∀ i, ∃ y ∈ x, (checked A x).child i = checked A y) ∧
      ∀ y ∈ x, ∃ i, (checked A x).child i = checked A y ∧ (checked A x).weight i = ⊤ := by
  rw [checked_eq A x,node]
  constructor
  · exact fun i => ⟨_,((equivShrink.{0} ↥x).symm i).property,rfl⟩
  intro y h
  refine ⟨equivShrink.{0} ↥x ⟨y,h⟩,?_,rfl⟩
  simp [Name.child]

variable [CompleteBooleanAlgebra A]

theorem child_mem (U : Point A) (x : Name A) (i : x.idx) (p : U.holds (x.weight i)) :
    U.model.mem (U.proj (x.child i)) (U.proj x) := by
  apply (U.mem _ _).mpr
  apply U.mono p
  exact le_iSup_of_le i (by rw [Name.refl,inf_top_eq])

theorem checked_mem (U : Point A) {x y : 𝕍} (p : x ∈ y) :
    U.model.mem (U.proj (checked A x)) (U.proj (checked A y)) := by
  obtain ⟨i,t,h⟩ := (checked_children A y).2 x p
  rw [← t]
  exact child_mem U _ i (h.symm ▸ U.top)

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
