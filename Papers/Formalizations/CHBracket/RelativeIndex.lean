import Formalizations.CHBracket.RelativeSource

/-!
# Large predicates over an arbitrary ground

The filter decides subsets of the index set that belong to the source.
The large-set quantifier itself can be applied to any external predicate.
Its negation law will only be used after constructing the corresponding set.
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

/-- A measured set in the source, with its filter coded in the ambient model. -/
structure Index (W : Frame (S := S) κ) where
  I : S.Domain
  D : S.Domain
  internal : Internal_d S I W.U D
  filter : Filter_d S I W.U D

def Frame.single (W : Frame (S := S) κ) : Index W :=
  ⟨κ,W.D,W.internal,W.ultrafilter⟩

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)
variable {p q : S.Domain → Prop} {A B : S.Domain}

abbrev i_mem := (P.internal _ P.filter.1).1
abbrev carrier : W.X.Domain := ⟨P.I,P.i_mem⟩

def Big (p : S.Domain → Prop) : Prop := ∃ A, S.mem A P.D ∧ ∀ x, S.mem x A → p x

theorem all (h : ∀ i, S.mem i P.I → p i) : P.Big p := ⟨_,P.filter.1,h⟩

theorem mono (h : P.Big p) (r : ∀ i, S.mem i P.I → p i → q i) : P.Big q := by
  obtain ⟨_,a,v⟩ := h
  exact ⟨_,a,fun i m => r i ((P.internal _ a).2 _ m) (v i m)⟩

theorem congr (h : ∀ i, S.mem i P.I → (p i ↔ q i)) : P.Big p ↔ P.Big q :=
  ⟨fun m => P.mono m (fun i t => (h i t).mp),fun m => P.mono m (fun i t => (h i t).mpr)⟩

theorem both : P.Big (fun i => p i ∧ q i) ↔ P.Big p ∧ P.Big q := by
  refine ⟨fun h => ⟨P.mono h (fun _ _ => And.left),P.mono h (fun _ _ => And.right)⟩,?_⟩
  rintro ⟨⟨A,m,h⟩,⟨B,n,k⟩⟩
  obtain ⟨C,t,u⟩ := P.filter.2.2.2.1 A m B n
  exact ⟨_,t,fun x e => ⟨h _ ((u _).mp e).1,k _ ((u _).mp e).2⟩⟩

theorem point (h : P.Big p) : ∃ i, S.mem i P.I ∧ p i := by
  obtain ⟨A,m,t⟩ := h
  obtain ⟨i,b,_⟩ := P.filter.2.1 A m
  exact ⟨_,(P.internal _ m).2 _ b,t i b⟩

theorem disjoint (h : P.Big p) (k : P.Big (fun i => ¬ p i)) : False := by
  obtain ⟨_,_,t,u⟩ := P.point (P.both.mpr ⟨h,k⟩)
  exact u t

theorem read (m : S.mem A W.U) (h : ∀ x, S.mem x A ↔ S.mem x P.I ∧ p x) :
    S.mem A P.D ↔ P.Big p := by
  refine ⟨fun t => ⟨_,t,fun i k => ((h _).mp k).2⟩,?_⟩
  rintro ⟨B,b,r⟩
  exact P.filter.2.2.1 _ b _ m (fun _ t => ((h _).mp t).1)
    (fun _ t => (h _).mpr ⟨(P.internal _ b).2 _ t,r _ t⟩)

theorem complement (m : S.mem A W.U) (h : ∀ x, S.mem x A ↔ S.mem x P.I ∧ p x) :
    P.Big (fun i => ¬ p i) ↔ ¬ P.Big p := by
  refine ⟨fun k t => P.disjoint t k,fun n => ?_⟩
  rcases P.filter.2.2.2.2.1 _ m (fun _ t => ((h _).mp t).1) with a|⟨B,b,r⟩
  · exact False.elim (n ((P.read m h).mp a))
  refine ⟨_,b,fun i k t => ?_⟩
  obtain ⟨s,w⟩ := (r _).mp k
  exact w ((h _).mpr ⟨s,t⟩)

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
