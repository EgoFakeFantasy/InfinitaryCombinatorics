import Formalizations.CHBracket.ProductPower

/-!
# Every element of the second world comes from an internal array

Represent a graph in M₁ by a sequence B(j) in M₀. Define the cell (i,j)
by reading B(j) at i, with a default when the reading is not unique.
Łoś is applied separately for each i. We never intersect κ many
measure-one sets to obtain uniform representatives.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower

namespace Cell

def unique : Test 3 := .all (.equiv (.edge 3 2 0) (.eq 1 0))

def read : Test 4 := .either (unique.sub ![0,1,2])
  (.both (.eq 0 3) (.neg (.ex (unique.sub ![0,2,3]))))

def Single (W : World) (G x y : Z) : Prop :=
  ∀ z ∈ W.U, x.pair z ∈ G ↔ y = z

def value (W : World) (G x : Z) : Val W :=
  if h : ∃ y : Val W, Single W G x y.val then h.choose else W.inhabited.some

theorem found {W : World} {G x y : Z} (m : y ∈ W.U) (a : Single W G x y) :
    (value W G x).val = y := by
  have h : ∃ t : Val W, Single W G x t.val := ⟨⟨_,m⟩,a⟩
  rw [value,dite_eq_left h]
  exact (h.choose_spec y m).mp ((a y m).mpr rfl)

theorem reading (W : World) (G x y : Z) (h : y ∈ W.U) :
    read.eval W ![y,x,G,W.inhabited.some.val] ↔ (value W G x).val = y := by
  change (Single W G x y ∨ y = W.inhabited.some.val ∧ ¬ ∃ t ∈ W.U, Single W G x t) ↔ _
  by_cases m : ∃ t : Val W, Single W G x t.val
  · obtain ⟨t,e⟩ := m
    rw [or_iff_left (fun b => b.2 ⟨_,t.property,e⟩)]
    exact ⟨found h,fun a => a ▸ (found t.property e).symm ▸ e⟩
  rw [value,dite_eq_right m]
  have n : ¬ ∃ t ∈ W.U, Single W G x t := fun ⟨_,b,e⟩ => m ⟨⟨_,b⟩,e⟩
  rw [or_iff_right (fun e => n ⟨_,h,e⟩),and_iff_left n,eq_comm]

end Cell

namespace Source
variable (S : Source κ) (g : S.Listed)

def transpose (b : S.T) : S.arrays := by
  let p : Test 5 := .ex (.both (.edge 4 2 0) (Cell.read.sub ![1,3,0,5]))
  refine ArrayRep.tabulate S.k p ![b.code,S.W.inhabited.some.val]
    (by intro i;fin_cases i <;> [exact b.graph;exact S.W.inhabited.some.property])
    (fun i j => Cell.value S.W (b.f j).val (idx i)) ?_
  intro i j y hy
  change (∃ t ∈ S.W.U, (idx j).pair t ∈ b.code ∧
    Cell.read.eval S.W ![y,idx i,t,S.W.inhabited.some.val]) ↔ _
  rw [← Cell.reading _ _ _ _ hy]
  constructor
  · rintro ⟨t,_,e,a⟩
    rwa [graphOn_iff.mp e]
  exact fun h => ⟨_,(b.f j).property,graphOn_iff.mpr rfl,h⟩

theorem read_column (b : S.T) (a : Rep S.world κ) (e : S.collapse b = a.code)
    (i : Stage κ) : S.collapse ((S.transpose b).row i) = (a.f i).val := by
  obtain ⟨t,ht⟩ := S.elems.mp (a.f i).property
  have r := S.test_los Cell.unique ![t,S.point i,b]
  change ∀ᶠ j in S.U, Cell.Single S.world (S.collapse b) (S.collapse (S.point i))
    (S.collapse t) ↔ Cell.Single S.W (b.f j).val (idx i) (t.f j).val at r
  rw [e,S.at_point,ht] at r
  have v : Cell.Single S.world a.code (idx i) (a.f i).val := fun _ _ => graphOn_iff
  exact (S.congruent (r.mono fun j l => Subtype.ext
    (Cell.found (t.f j).property (l.mp v)))).trans ht

theorem all_rows (a : Rep S.world κ) : ∃ b, S.rows b = a := by
  obtain ⟨b,e⟩ := S.elems.mp a.graph
  have f : (S.rows (S.transpose b)).f = a.f :=
    funext fun i => Subtype.ext (S.read_column b a e i)
  exact ⟨_,(show ∀ a b : Rep S.world κ, a.f = b.f → a = b from
    by rintro ⟨_,_⟩ ⟨_,_⟩ q; cases q; rfl) _ _ f⟩

theorem product_range (x : Z) :
    x ∈ (S.second g).world.U ↔ ∃ a, S.twice g a = x := by
  refine ⟨fun h => ?_,fun ⟨a,e⟩ => e ▸ (S.second g).hit (S.rows a)⟩
  obtain ⟨b,rfl⟩ := (S.second g).elems.mp h
  obtain ⟨a,e⟩ := S.all_rows b
  exact ⟨a,congrArg (S.second g).collapse e⟩

end Source
end InternalPower
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
