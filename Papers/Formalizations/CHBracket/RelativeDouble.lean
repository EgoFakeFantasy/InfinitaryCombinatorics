import Formalizations.CHBracket.RelativeFubini
import Formalizations.CHBracket.RelativeRectangle

/-!
# The Fubini product measures the internal square

A large set in the product contains two distinct points in one row.
The dichotomy is the step that uses weak amenability.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Frame
variable (W : Frame (S := S) κ)

theorem cut_not {A B} (a : S.mem A W.U) (b : S.mem B W.U) :
    ∃ C, S.mem C W.U ∧ ∀ x, S.mem x C ↔ S.mem x A ∧ ¬ S.mem x B := by
  let F : W.X.Domain := ⟨_,a⟩
  let G : W.X.Domain := ⟨_,b⟩
  obtain ⟨C,c⟩ := KP.difference_exists_d W.base G F
  refine ⟨_,C.property,fun x => ?_⟩
  exact ⟨fun m => (c ⟨_,W.down C.property m⟩).mp m,
    fun m => (c ⟨_,W.down a m.1⟩).mpr m⟩

theorem cut_and {A B} (a : S.mem A W.U) (b : S.mem B W.U) :
    ∃ C, S.mem C W.U ∧ ∀ x, S.mem x C ↔ S.mem x A ∧ S.mem x B := by
  let F : W.X.Domain := ⟨_,a⟩
  let G : W.X.Domain := ⟨_,b⟩
  have K := W.base
  obtainₛ C, c := ⟪x ∈ F | x ∈ G⟫ via₀ K
  refine ⟨_,C.property,fun x => ?_⟩
  exact ⟨fun m => (c ⟨_,W.down C.property m⟩).mp m,
    fun m => (c ⟨_,W.down a m.1⟩).mpr m⟩

theorem second_filter : Filter_d S W.box W.U W.second := by
  refine ⟨(W.second_iff _).mpr ⟨W.box_mem,fun _ h => h,
    W.single.all fun _ m => W.single.all fun _ n => W.in_box m n⟩,?_,?_,?_,?_,?_⟩
  · intro R r
    obtain ⟨_,_,_,_,h⟩ := W.second_point r
    exact ⟨_,h,h⟩
  · intro A a B b s t
    exact (W.second_iff _).mpr ⟨b,s,W.single.mono ((W.second_iff _).mp a).2.2
      fun _ _ p => W.single.mono p fun _ _ q => t _ q⟩
  · intro A a B b
    obtain ⟨m,s,u⟩ := (W.second_iff _).mp a
    obtain ⟨n,_,v⟩ := (W.second_iff _).mp b
    obtain ⟨C,r,t⟩ := W.cut_and m n
    refine ⟨_,(W.second_iff C).mpr ⟨r,fun _ h => s _ ((t _).mp h).1,?_⟩,t⟩
    exact W.single.mono (W.single.both.mpr ⟨u,v⟩) fun _ _ e =>
      W.single.mono (W.single.both.mpr e) fun _ _ f => (t _).mpr f
  · intro A a s
    by_cases m : S.mem A W.second
    · exact .inl m
    obtain ⟨C,r,t⟩ := W.cut_not W.box_mem a
    have u := (W.second_neg a).mpr fun p => m ((W.second_iff _).mpr ⟨a,s,p⟩)
    exact .inr ⟨_,(W.second_iff C).mpr ⟨r,fun _ h => ((t _).mp h).1,
      W.single.mono u fun _ i v => W.single.mono v fun _ j e =>
        (t _).mpr ⟨W.in_box i j,e⟩⟩,t⟩
  intro p _ A a h
  obtain ⟨i,_,B,m,t⟩ := W.single.point ((W.second_iff _).mp a).2.2
  obtain ⟨j,k,x,y,n⟩ := W.two_points m
  exact n (W.pair_inj (((h _).mp (t j x)).trans ((h _).mp (t k y)).symm)).2

def double : Index W :=
  ⟨W.box,W.second,fun _ h => ⟨((W.second_iff _).mp h).1,((W.second_iff _).mp h).2.1⟩,W.second_filter⟩

/-- This direction holds for arbitrary predicates. -/
theorem nested {p : S.Domain → Prop} (u : W.double.Big p) :
    W.single.Big (fun i => W.single.Big (fun j => p (W.pair i j))) := by
  obtain ⟨A,a,h⟩ := u
  exact W.single.mono ((W.second_iff _).mp a).2.2 fun _ _ t =>
    W.single.mono t fun _ _ k => h _ k

/-- The reverse direction uses a representing set in the small model. -/
theorem fubini {A} (a : S.mem A W.U) {p : S.Domain → Prop}
    (t : ∀ x, S.mem x A ↔ S.mem x W.box ∧ p x) :
    W.double.Big p ↔ W.single.Big (fun i => W.single.Big (fun j => p (W.pair i j))) := by
  refine ⟨W.nested,fun m => (W.double.read a t).mp ((W.second_iff _).mpr
    ⟨a,fun _ k => ((t _).mp k).1,?_⟩)⟩
  exact W.single.mono m fun _ i b => W.single.mono b fun _ j e =>
    (t _).mpr ⟨W.in_box i j,e⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
