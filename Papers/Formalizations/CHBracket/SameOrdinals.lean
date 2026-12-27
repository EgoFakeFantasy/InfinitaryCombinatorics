import Formalizations.CHBracket.GroundNames

/-!
# Ground inclusion and preservation of the ordinals

Every member below a checked name comes from a retained ground set.
Every extension rank is bounded by the collapse of an ordinal of the
ground. These statements concern the actual external membership relation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open InfinitaryCombinatorics.Forcing.Boolean

variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}

structure Evaluation (G : Ground) (A : Type) [CompleteBooleanAlgebra A] where
  S : Set (Name A)
  C : Set A
  U : Point A
  small : S.Countable
  stable : Stable (names A) S
  edge : Follows S C U
  check : ∀ x ∈ G.X, checked A x ∈ S
  shape : ∀ y ∈ S, CountableModels.shape y ∈ G.X
  bound : ∀ y ∈ S, height y ∈ G.X

namespace Evaluation
variable (E : Evaluation G A)

def part : Fragment E.U.model :=
  extension E.small ⟨_,E.check _ G.inh.choose_spec⟩ E.stable E.edge

abbrev result := E.part.result
abbrev val : E.S → 𝕍 := E.part.col

theorem entries (x : E.S) (z : 𝕍) :
    z ∈ E.val x ↔ ∃ y : E.S, E.U.model.mem (E.U.proj y) (E.U.proj x) ∧ E.val y = z :=
  E.part.child _ _

theorem same {x y : E.S} (e : E.U.proj x = E.U.proj y) : E.val x = E.val y :=
  E.part.same e

theorem edge_mem (x : E.S) (z : 𝕍) : z ∈ E.val x ↔
    ∃ i, ∃ m : x.val.child i ∈ E.S, x.val.weight i ∈ E.C ∧ E.U.holds (x.val.weight i) ∧
      E.val ⟨_,m⟩ = z := by
  constructor
  · intro h
    obtain ⟨y,p,rfl⟩ := (E.entries x _).mp h
    obtain ⟨i,m,c,u,r⟩ := E.edge y y.property x x.property p
    exact ⟨i,m,c,u,E.same r.symm⟩
  rintro ⟨i,m,_,u,rfl⟩
  exact (E.entries x _).mpr ⟨⟨_,m⟩,child_mem _ _ i u,rfl⟩

def lift (x : G.X) : E.S := ⟨_,E.check x x.property⟩

theorem check_val (x : G.X) : E.val (E.lift x) = G.col x := by
  induction x using (InvImage.wf (fun t : G.X => t.val) ZFSet.mem_wf).induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨i,t,_,_,rfl⟩ := (E.edge_mem _ _).mp m
      obtain ⟨y,r,k⟩ := (checked_children A x.val).1 i
      have hy : y ∈ G.X := by
        have a := E.shape _ t
        change CountableModels.shape ((checked A x.val).child i) ∈ G.X at a
        rwa [k,shape_checked] at a
      exact (G.child x _).mpr ⟨⟨_,hy⟩,r,(ih ⟨_,hy⟩ r).symm.trans
        (congrArg E.val (Subtype.ext k.symm))⟩
    intro m
    obtain ⟨y,t,rfl⟩ := (G.child _ _).mp m
    exact (E.entries _ _).mpr ⟨E.lift y,checked_mem _ t,ih y t⟩

theorem subset : G.result.V ⊆ E.result.V := by
  intro z hz
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
  exact ZFSet.mem_range.mpr ⟨E.lift x,E.check_val x⟩

def level (x : E.S) : G.X := ⟨_,E.bound _ x.property⟩

theorem rank_bound (x : E.S) : (E.val x).rank ≤ (G.col (E.level x)).rank := by
  induction x using (InvImage.wf (fun t : E.S => height t.val) ZFSet.mem_wf).induction with
  | h x ih =>
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨i,t,_,_,rfl⟩ := (E.edge_mem _ _).mp hz
    have p := height_child x.val i
    exact (ih ⟨_,t⟩ p).trans_lt (ZFSet.rank_lt_of_mem ((G.mem _ _).mpr p))

theorem over : Over G.result E.result := by
  refine ⟨E.subset,fun x o => ⟨fun h => ?_,fun h => E.subset h⟩⟩
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp h
  exact G.bounded o _ (ZFSet.isOrdinal_toZFSet _) (E.rank_bound y)

end Evaluation
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
