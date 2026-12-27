import Formalizations.CHBracket.HostPairing

/-!
# Checking a bijection with a set of ordered pairs

The test checks the relation only on the prescribed rectangle. Its
restriction to that rectangle is the graph of the recovered equivalence.
Separation and collection put that graph in the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Matching

def Exact (A B G : Z) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, ZFSet.pair x y ∈ G ∧ ∀ z ∈ B, ZFSet.pair x z ∈ G → y = z) ∧
  (∀ y ∈ B, ∃ x ∈ A, ZFSet.pair x y ∈ G ∧ ∀ z ∈ A, ZFSet.pair z y ∈ G → x = z)

def test : Test 3 :=
  .both
    (.allIn 1 (.exIn 3 (.both (.edge 2 1 0) (.allIn 4 (.thenP (.edge 3 2 0) (.eq 1 0))))))
    (.allIn 2 (.exIn 2 (.both (.edge 2 0 1) (.allIn 3 (.thenP (.edge 3 0 2) (.eq 1 0))))))

theorem test_iff (A B G : Z) (W : World) : test.eval W ![G,A,B] ↔ Exact A B G := Iff.rfl

def table {A B : Z} (e : ↥A ≃ ↥B) := ZFSet.range fun i : ↥A => i.val.pair (e i).val

variable {A B G : Z} {W : World}

theorem edge (e : ↥A ≃ ↥B) (x : ↥A) (y : Z) :
    x.val.pair y ∈ table e ↔ (e x).val = y := by
  unfold table
  rw [ZFSet.mem_range]
  simp only [ZFSet.pair_inj,Subtype.val_inj,exists_eq_left]

theorem exact_table (e : ↥A ≃ ↥B) : Exact A B (table e) := by
  constructor
  · intro x h
    let a : ↥A := ⟨x,h⟩
    exact ⟨_,(e a).property,(edge e a _).mpr rfl,fun z _ m => (edge e a z).mp m⟩
  intro y h
  obtain ⟨a,q⟩ := e.surjective ⟨y,h⟩
  have t : (e a).val = y := congrArg Subtype.val q
  refine ⟨_,a.property,(edge e a y).mpr t,fun z u m => ?_⟩
  have b : e a = e ⟨z,u⟩ := Subtype.ext (t.trans ((edge e ⟨z,u⟩ y).mp m).symm)
  exact congrArg Subtype.val (e.injective b)

theorem Exact.equiv (m : Exact A B G) :
    ∃ e : ↥A ≃ ↥B, ∀ x : ↥A, ∀ y ∈ B, x.val.pair y ∈ G ↔ (e x).val = y := by
  have one (x : ↥A) : ∃ y : ↥B, ∀ z ∈ B, x.val.pair z ∈ G ↔ y.val = z := by
    obtain ⟨y,t,h,f⟩ := m.1 _ x.property
    exact ⟨⟨y,t⟩,fun z u => ⟨f z u,fun r => (show y = z from r) ▸ h⟩⟩
  choose f d using one
  have inj : Function.Injective f := by
    intro x y b
    obtain ⟨a,_,_,u⟩ := m.2 _ (f x).property
    have t := u x.val x.property ((d x _ (f x).property).mpr rfl)
    have p := u y.val y.property ((d y _ (f x).property).mpr (congrArg Subtype.val b.symm))
    exact Subtype.ext (t.symm.trans p)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,u,t,_⟩ := m.2 _ y.property
    exact ⟨⟨x,u⟩,Subtype.ext ((d ⟨x,u⟩ _ y.property).mp t)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,d⟩

theorem Exact.chart (m : Exact A B G) (a : A ∈ W.U) (b : B ∈ W.U) (g : G ∈ W.U) :
    ∃ e : ↥A ≃ ↥B, table e ∈ W.U := by
  obtain ⟨e,d⟩ := m.equiv
  refine ⟨e,World.relation a b (.edge 2 1 0) ![G] (by intro n;fin_cases n;exact g) ?_⟩
  intro z
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,x.property,_,(e x).property,rfl,(d x _ (e x).property).mpr rfl⟩
  rintro ⟨x,u,y,v,rfl,t⟩
  exact (edge e ⟨x,u⟩ y).mpr ((d ⟨x,u⟩ _ v).mp t)

end Matching

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
