import Formalizations.CHBracket.SeedCalculation

/-!
# Projecting an internal table and selecting witnesses

The table can be given by a definition over M₁ with M₁ parameters.
It is read back as a subset of κ × κ before the least witnesses
are chosen in M₀.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace World
variable {W : World} {R : Z}

theorem chooseCells (base : K κ ∈ W.U) (m : R ∈ W.U) :
    ∃ f : Stage κ → Stage κ, Ramsey.graph f ∈ W.U ∧
      ∀ i, (∃ j, rowOf R i j) → rowOf R i (f i) := by
  choose f e using Measured.select_one (rowOf (κ := κ) R)
  let p : Test 4 := .either
    (.both (.edge 2 1 0) (.allIn 3 (.thenP (.mem 0 1) (.neg (.edge 3 2 0)))))
    (.both (.eq 1 0) (.neg (.exIn 3 (.edge 3 2 0))))
  refine ⟨f,World.graph_of base p ![R,K κ] (by intro j;fin_cases j <;> [exact m;exact base]) _ ?_,
    fun i t => ((e i).resolve_right (fun a => a.2 t)).1⟩
  intro i j
  have d : Measured.selected (rowOf R) i j ↔ f i = j :=
    ⟨fun u => (e i).unique u,fun q => q ▸ e i⟩
  refine Iff.trans ?_ d
  change (((idx i).pair (idx j) ∈ R ∧
    (∀ z ∈ K κ, z ∈ idx j → (idx i).pair z ∉ R)) ∨
    (idx i = idx j ∧ ¬ ∃ z ∈ K κ, (idx i).pair z ∈ R)) ↔ _
  simp only [allK,exK,idx_lt,idx_inj.eq_iff,Measured.selected,rowOf]

theorem projected (base : K κ ∈ W.U) (m : R ∈ W.U) :
    subsetCode {i : Stage κ | ∃ j, rowOf R i j} ∈ W.U := by
  refine section_of base (.exIn 2 (.edge 2 1 0)) ![R,K κ]
    (by intro j;fin_cases j <;> [exact m;exact base]) _ ?_
  intro i
  change (∃ z ∈ K κ, (idx i).pair z ∈ R) ↔ ∃ j : Stage κ, rowOf R i j
  rw [exK]
  rfl

end World

namespace InternalPower
variable {W : World} {n : ℕ}

/-- Precompose an enumerated family with a graph in the source. -/
def Rep.reindex (a : Rep W κ) (base : K κ ∈ W.U) {f : Stage κ → Stage κ}
    (m : Ramsey.graph f ∈ W.U) : Rep W κ where
  f i := a.f (f i)
  graph := by
    let p : Test 5 := .exIn 2 (.both (.edge 4 2 0) (.edge 5 0 1))
    refine World.indexed base (x := idx) (fun _ => entries) p ![K κ,Ramsey.graph f,a.code]
      (by intro i;fin_cases i <;> [exact base;exact m;exact a.graph])
      _ (fun i => (a.f (f i)).property) ?_
    intro i y _
    change (∃ z ∈ K κ, (idx i).pair z ∈ Ramsey.graph f ∧ z.pair y ∈ a.code) ↔ _
    simp only [exK,graph_iff,Rep.code,graphOn_iff,exists_eq_left']

theorem DefRel.test2 (p : Test (n+2)) (v : Fin n → Z) (m : ∀ i, v i ∈ W.U) :
    DefRel W (fun ρ : Vars W 2 => p.eval W (Fin.cons (ρ 0).val (Fin.cons (ρ 1).val v))) := by
  let a : Fin (n+2) → Slot W 2 :=
    Fin.cons (.inl 0) (Fin.cons (.inl 1) (fun i => .inr ⟨_,m i⟩))
  refine ⟨_,p,a,fun ρ => ?_⟩
  have q : read ρ ∘ a = Fin.cons (ρ 0).val (Fin.cons (ρ 1).val v) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [q]

namespace Source
variable (S : Source κ) (g : S.Listed)

include g in
theorem commonRelation {P : Vars S.world 2 → Prop} (h : DefRel S.world P) :
    ∃ R ∈ S.W.U, ∀ i j : Stage κ, rowOf R i j ↔
      P ![DefRel.input S.xbase j,DefRel.input S.xbase i] := by
  obtain ⟨_,p,v,m,e⟩ := h.binary
  let R := ZFSet.pairSep (fun x y => p.eval S.world (Fin.cons y (Fin.cons x v))) (K κ) (K κ)
  have r : R ∈ S.world.U := World.relation S.xbase S.xbase p v m (fun _ => ZFSet.mem_pairSep)
  have t : R ∈ S.W.U := by
    refine S.tableBack g r ?_
    intro z hz
    obtain ⟨x,hx,y,hy,q,_⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨x,hx,y,hy,q⟩
  refine ⟨R,t,fun i j => ?_⟩
  rw [rowOf,ZFSet.mem_pairSep,← e]
  constructor
  · rintro ⟨x,_,y,_,a,b⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp a
    exact b
  exact fun u => ⟨_,entry _,_,entry _,rfl,u⟩

end Source
end InternalPower
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
