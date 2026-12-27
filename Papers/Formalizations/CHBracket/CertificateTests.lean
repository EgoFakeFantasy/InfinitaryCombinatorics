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


structure Certificate (S : Structure.{1}) where
  outer : Extensional S
  U : S.Domain
  trans : S.TransitiveSet U
  inh : ∃ x, S.mem x U
  pair : ∀ x, S.mem x U → ∀ y, S.mem y U → ∃ z, S.mem z U ∧ KPair_d S z x y
  F : S.Domain
  D : S.Domain
  slots : Variables_d S U F
  atoms : Atomic_d S U F D
  ops : Operations_d S U D
  instances : Instances_d S U D

namespace Certificate
variable {S : Structure.{1}} (C : Certificate S) {I : Type 1}

abbrev T := {x // S.mem x C.U}
abbrev M : Structure.{1} :=
  ⟨C.T,⟨⟨_,C.inh.choose_spec⟩⟩,fun x y => S.mem x.val y.val⟩

theorem ext : Extensional C.M := by
  constructor
  intro x y h
  exact Subtype.ext (C.outer.eq_of_same_members _ _ fun z =>
    ⟨fun a => (h ⟨z,C.trans _ x.property _ a⟩).mp a,
      fun a => (h ⟨z,C.trans _ y.property _ a⟩).mpr a⟩)

def node (x y : C.T) : C.T :=
  ⟨_,(C.pair _ x.property _ y.property).choose_spec.1⟩

theorem code (x y : C.T) : KPair_d S (C.node x y).val x.val y.val :=
  (C.pair _ x.property _ y.property).choose_spec.2

theorem edge (A : S.Domain) (x y : C.T) :
    Link_d S A x.val y.val ↔ S.mem (C.node x y).val A := by
  constructor
  · rintro ⟨z,m,h⟩
    rw [kpair_unique_l S C.outer (C.code x y) h]
    exact m
  exact fun h => ⟨_,h,C.code x y⟩

theorem deep (A : S.Domain) (x y : C.T) (z : S.Domain) :
    Nested_d S A x.val y.val z ↔ Link_d S A (C.node x y).val z := by
  constructor
  · rintro ⟨t,h,k⟩
    rw [kpair_unique_l S C.outer (C.code x y) h]
    exact k
  exact fun h => ⟨_,C.code x y,h⟩

def push (u : I → C.T) (i : C.T × I) : C.T := C.node i.1 (u i.2)

def Maps (u v : I → C.T) : Prop :=
  ∃ f, S.mem f C.F ∧ ∀ i, Link_d S f (u i).val (v i).val

def TestSet (u : I → C.T) (P : I → Prop) : Prop :=
  ∃ A, S.mem A C.D ∧ ∀ i, S.mem (u i).val A ↔ P i

variable {C} {u v w : I → C.T} {P Q : I → Prop}

theorem identity (u : I → C.T) : C.Maps u u := by
  obtain ⟨f,a,t⟩ := C.slots.1
  exact ⟨f,a,fun i => t _ (u i).property⟩

theorem const (u : I → C.T) (c : C.T) : C.Maps u (fun _ => c) := by
  obtain ⟨f,a,t⟩ := C.slots.2.1 _ c.property
  exact ⟨f,a,fun i => t _ (u i).property⟩

theorem head (u : I → C.T) : C.Maps (C.push u) Prod.fst := by
  obtain ⟨f,a,t⟩ := C.slots.2.2.1
  refine ⟨f,a,fun i => ?_⟩
  exact (C.deep _ i.1 (u i.2) _).mp (t _ i.1.property _ (u i.2).property)

theorem Maps.shift (h : C.Maps u v) : C.Maps (C.push u) (fun i => v i.2) := by
  obtain ⟨f,a,t⟩ := h
  obtain ⟨g,b,r⟩ := C.slots.2.2.2 _ a
  refine ⟨g,b,fun i => ?_⟩
  exact (C.deep _ i.1 (u i.2) _).mp
    (r _ i.1.property _ (u i.2).property _ (v i.2).property (t i.2))

theorem Maps.atomic (a : C.Maps u v) (b : C.Maps u w) :
    C.TestSet u (fun i => S.mem (v i).val (w i).val) ∧
    C.TestSet u (fun i => v i = w i) ∧ C.TestSet u (fun i => S.MemberSubset (v i).val (w i).val) := by
  obtain ⟨f,h,s⟩ := a
  obtain ⟨g,k,t⟩ := b
  obtain ⟨A,p,B,q,D,r,e⟩ := C.atoms _ h _ k
  have l (i : I) := e _ (u i).property _ (v i).property _ (w i).property (s i) (t i)
  exact ⟨⟨A,p,fun i => (l i).1⟩,⟨B,q,fun i => (l i).2.1.trans Subtype.val_inj⟩,
    ⟨D,r,fun i => (l i).2.2⟩⟩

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
  exact ⟨fun ⟨z,m,p⟩ => ⟨⟨z,m⟩,(t (⟨z,m⟩,i)).mp ((C.edge _ ⟨z,m⟩ (u i)).mp p)⟩,
    fun ⟨z,p⟩ => ⟨_,z.property,(C.edge _ z (u i)).mpr ((t (z,i)).mpr p)⟩⟩

theorem all {R : C.T × I → Prop} (a : C.TestSet (C.push u) R) :
    C.TestSet u (fun i => ∀ z, R (z,i)) :=
  a.neg.ex.neg.congr fun _ => by simp

end TestSet
end Certificate
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
