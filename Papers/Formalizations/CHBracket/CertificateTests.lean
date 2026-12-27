import Formalizations.CHBracket.TestAlgebra

/-!
# Interpreting a finite closure certificate

The input of a predicate is a single element of U. Binding a variable
replaces this input by its ordered pair with the new variable. Graphs
are only required to return a value on the inputs used by the proof.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

structure Certificate where
  U : Z
  trans : U.IsTransitive
  inh : Nonempty ↥U
  pair : ∀ x ∈ U, ∀ y ∈ U, ZFSet.pair x y ∈ U
  F : Z
  D : Z
  slots : Variables_d sets U F
  atoms : Atomic_d sets U F D
  ops : Operations_d sets U D
  instances : Instances_d sets U D

namespace Certificate
variable (C : Certificate) {I : Type 1}

abbrev M := structureOn C.U C.inh
abbrev T := ↥C.U

theorem ext : Extensional C.M := by
  constructor
  intro x y h
  exact Subtype.ext (ZFSet.ext fun z =>
    ⟨fun a => (h ⟨z,C.trans _ x.property a⟩).mp a,fun a => (h ⟨z,C.trans _ y.property a⟩).mpr a⟩)

def push (u : I → C.T) (i : C.T × I) : C.T :=
  ⟨_,C.pair _ i.1.property _ (u i.2).property⟩

def Maps (u v : I → C.T) : Prop :=
  ∃ f ∈ C.F, ∀ i, Link_d sets f (u i).val (v i).val

def TestSet (u : I → C.T) (P : I → Prop) : Prop :=
  ∃ A ∈ C.D, ∀ i, (u i).val ∈ A ↔ P i

variable {C} {u v w : I → C.T} {P Q : I → Prop}

theorem identity (u : I → C.T) : C.Maps u u := by
  obtain ⟨f,a,t⟩ := C.slots.1
  exact ⟨f,a,fun i => t _ (u i).property⟩

theorem const (u : I → C.T) (c : C.T) : C.Maps u (fun _ => c) := by
  obtain ⟨f,a,t⟩ := C.slots.2.1 _ c.property
  exact ⟨f,a,fun i => t _ (u i).property⟩

theorem head (u : I → C.T) : C.Maps (C.push u) Prod.fst := by
  obtain ⟨f,a,t⟩ := C.slots.2.2.1
  refine ⟨f,a,fun i => (link_iff _ _ _).mpr ?_⟩
  exact (nested_iff _ _ _ _).mp (t _ i.1.property _ (u i.2).property)

theorem Maps.shift (h : C.Maps u v) : C.Maps (C.push u) (fun i => v i.2) := by
  obtain ⟨f,a,t⟩ := h
  obtain ⟨g,b,r⟩ := C.slots.2.2.2 _ a
  refine ⟨g,b,fun i => (link_iff _ _ _).mpr ?_⟩
  exact (nested_iff _ _ _ _).mp
    (r _ i.1.property _ (u i.2).property _ (v i.2).property (t i.2))

theorem Maps.atomic (a : C.Maps u v) (b : C.Maps u w) :
    C.TestSet u (fun i => (v i).val ∈ (w i).val) ∧
    C.TestSet u (fun i => v i = w i) ∧ C.TestSet u (fun i => (v i).val ⊆ (w i).val) := by
  obtain ⟨f,h,s⟩ := a
  obtain ⟨g,k,t⟩ := b
  obtain ⟨A,p,B,q,D,r,e⟩ := C.atoms _ h _ k
  have l (i : I) := e _ (u i).property _ (v i).property _ (w i).property (s i) (t i)
  exact ⟨⟨A,p,fun i => (l i).1⟩,⟨B,q,fun i => (l i).2.1.trans Subtype.val_inj⟩,
    ⟨D,r,fun i => (l i).2.2.trans ⟨fun a {_} => a _,fun a _ b => a b⟩⟩⟩

namespace TestSet

theorem congr (p : C.TestSet u P) (h : ∀ i, P i ↔ Q i) : C.TestSet u Q :=
  (show P = Q from funext fun i => propext (h i)) ▸ p

theorem truth (u : I → C.T) : C.TestSet u (fun _ => True) :=
  ((identity u).atomic (identity u)).2.1.congr fun _ => iff_true_intro rfl

theorem neg (a : C.TestSet u P) : C.TestSet u (fun i => ¬ P i) := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,k,s⟩ := C.ops.1 _ h
  exact ⟨B,k,fun i => (s _ (u i).property).trans (not_congr (t i))⟩

theorem both (a : C.TestSet u P) (b : C.TestSet u Q) :
    C.TestSet u (fun i => P i ∧ Q i) := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,k,s⟩ := b
  obtain ⟨D,l,d⟩ := C.ops.2.1 _ h _ k
  exact ⟨D,l,fun i => (d _ (u i).property).trans (and_congr (t i) (s i))⟩

theorem either (a : C.TestSet u P) (b : C.TestSet u Q) :
    C.TestSet u (fun i => P i ∨ Q i) :=
  (a.neg.both b.neg).neg.congr fun _ => not_or.symm.not.trans not_not

theorem imp (a : C.TestSet u P) (b : C.TestSet u Q) :
    C.TestSet u (fun i => P i → Q i) :=
  (a.neg.either b).congr fun _ => imp_iff_not_or.symm

theorem iffE (a : C.TestSet u P) (b : C.TestSet u Q) :
    C.TestSet u (fun i => P i ↔ Q i) :=
  ((a.imp b).both (b.imp a)).congr fun _ => iff_iff_implies_and_implies.symm

theorem ex {R : C.T × I → Prop} (a : C.TestSet (C.push u) R) :
    C.TestSet u (fun i => ∃ z, R (z,i)) := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,k,s⟩ := C.ops.2.2 _ h
  refine ⟨B,k,fun i => (s _ (u i).property).trans ?_⟩
  exact ⟨fun ⟨z,m,p⟩ => ⟨⟨z,m⟩,(t (⟨z,m⟩,i)).mp ((link_iff _ _ _).mp p)⟩,
    fun ⟨z,p⟩ => ⟨_,z.property,(link_iff _ _ _).mpr ((t (z,i)).mpr p)⟩⟩

theorem all {R : C.T × I → Prop} (a : C.TestSet (C.push u) R) :
    C.TestSet u (fun i => ∀ z, R (z,i)) :=
  a.neg.ex.neg.congr fun _ => by simp

end TestSet
end Certificate
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
