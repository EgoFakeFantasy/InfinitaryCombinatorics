import Formalizations.UniversalNull.OldEvents

/-! The tests used to discard all copies are old rectangles. A fixed
mask can be pulled through the test since its threshold is positive. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {F : Stages B A} {n : ℕ}

def movedPoint (α : Dynamics A) (g : Move) :=
  stonePull (α.map g : BoundedLatticeHom A A)

theorem moved_residual (α : Dynamics A) (g : Move) :
    Tendsto (movedPoint α g) (residual (Point A)) (residual (Point A)) :=
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α.map g)
  residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)

def Away (H : Subgroup Move) (L : Set Input) :=
  ∀ g ∈ H, ∀ y ∈ L, g • y = y

theorem Away.commute {H : Subgroup Move} {L : Set Input} (sep : Away H L)
    {g h : Move} (hg : g ∈ H) (hh : Inside L h) : g * h = h * g :=
  Inside.commute (L := Lᶜ) (fun y k => sep g hg y (not_not.mp k)) hh disjoint_compl_left

theorem returns_invariant (α : Dynamics A) {H : Subgroup Move} {L : Set Input}
    (sep : Away H L) {q : A} (hq : Invariant α H q) (c : Fin (n+1) → Cell)
    (g : Move) (hg : g ∈ H) (x : Point A) :
    fibre (returns α q L c) (movedPoint α g x) = fibre (returns α q L c) x := by
  ext y
  have e (d : ℕ) (h : Move) (s : Sends L c d y h) :
      movedPoint α g x (α.map h q) = x (α.map h q) := by
    change x (α.map g (α.map h q)) = _
    rw [α.mul,sep.commute hg s.1,← α.mul,hq g hg]
  constructor
  · intro k
    apply Frequently.mono k
    rintro d ⟨h,s,a⟩
    exact ⟨h,s,(e d h s).mp a⟩
  intro k
  apply Frequently.mono k
  rintro d ⟨h,s,a⟩
  exact ⟨h,s,(e d h s).mpr a⟩

omit [IsDirectedOrder κ] in
theorem Stages.return_fibre (F : Stages B A) (j : κ) (a : B j) {w : A} (hw : w ∈ F.masks)
    (L : Set Input) (c : Fin (n+1) → Cell) (x : Point A) :
    fibre (returns F.act (F.emb j a ⊓ w) L c) x =
      {y | y ∈ fibre (returns (F.early j) a L c) (stonePull (F.emb j).toBoundedLatticeHom x) ∧ x w} := by
  ext y
  have e (g : Move) : x (F.act.map g (F.emb j a ⊓ w)) ↔
      stonePull (F.emb j).toBoundedLatticeHom x ((F.early j).map g a) ∧ x w := by
    rw [InfHomClass.map_inf,F.commute,F.stable _ hw,InfHomClass.map_inf]
    rfl
  constructor
  · intro h
    obtain ⟨d,g,_,k⟩ := (show ∃ᶠ d in atTop, ∃ g, Sends L c d y g ∧
      x (F.act.map g (F.emb j a ⊓ w)) from h).exists
    refine ⟨Frequently.mono h ?_,((e g).mp k).2⟩
    rintro r ⟨f,t,u⟩
    exact ⟨f,t,((e f).mp u).1⟩
  rintro ⟨h,k⟩
  apply Frequently.mono h
  rintro r ⟨f,t,u⟩
  exact ⟨f,t,(e f).mpr ⟨u,k⟩⟩

omit [IsDirectedOrder κ] in
theorem Stages.Old.slot {q : A} (old : F.Old q)
    {μ : Measure Input} [IsProbabilityMeasure μ] (s : Motion Move Input μ)
    (L : Set Input) (c : Fin (n+1) → Cell) (i : Fin (n+1))
    {D : Set (Fin n → Input)} (mD : MeasurableSet D) (k : ℕ) :
    (F.append s).Old
      ((present μ A).symm (event _ _ (testSlot_meas μ i (returns_meas F.act q L c) mD k))) := by
  classical
  obtain ⟨j,a,w,hw,rfl⟩ := old
  let z := (present μ (B j)).symm (event _ _
    (testSlot_meas μ i (returns_meas (F.early j) a L c) mD k))
  refine ⟨j,z,extend μ A w,⟨w,hw,rfl⟩,?_⟩
  apply (present μ A).injective
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun p => propext ?_
  let x := stonePull (F.emb j).toBoundedLatticeHom p.1
  let W := fibre (returns (F.early j) a L c) x
  change p.2 ∈ testSlot μ i (fibre (returns F.act (F.emb j a ⊓ w) L c) p.1) D k ↔
    p.2 ∈ testSlot μ i W D k ∧ p.1 w
  rw [F.return_fibre j a hw]
  by_cases t : p.1 w
  · simp only [t,and_true]
    rfl
  have nt : ¬ tol k < 0 := not_lt.mpr (by unfold tol; positivity)
  simp [testSlot,t,nt]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
