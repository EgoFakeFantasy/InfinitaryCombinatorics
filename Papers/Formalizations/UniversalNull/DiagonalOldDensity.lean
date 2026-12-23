import Formalizations.UniversalNull.OptionLocalMoves

/-! The diagonal fixed algebra is spanned by old fixed rectangles.
Collision-free tuples suffice and exceptional sets are still taken
in the order residual base, then almost every input. -/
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
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


def pointStabilizer (α : Dynamics A) (p : A) : Subgroup Move where
  carrier := {g | α.map g p = p}
  one_mem' := α.one _
  mul_mem' := by
    intro g h a v
    change α.map (g*h) p = p
    rw [← α.mul,show α.map h p = p from v]
    exact a
  inv_mem' := by
    intro g h
    change α.map g⁻¹ p = p
    have e := α.mul g⁻¹ g p
    rwa [inv_mul_cancel,α.one,show α.map g p = p from h] at e

omit [Fintype ι] in
theorem rectangle_inside {c : ι → Cell} (hc : Apart c) {g : Move} {i : ι}
    (h : Inside (cyl (c i)) g) (y : ι → Input) :
    (fun j => g • y j) ∈ rectangle c ↔ y ∈ rectangle c := by
  have atCell (j) : g • y j ∈ cyl (c j) ↔ y j ∈ cyl (c j) := by
    by_cases eq : i = j
    · subst j
      exact h.mem _
    by_cases k : y j ∈ cyl (c i)
    · exact iff_of_false (disjoint_left.mp (hc eq) ((h.mem _).mpr k))
        (disjoint_left.mp (hc eq) k)
    rw [h _ k]
  exact ⟨fun a j u => (atCell j).mp (a j u),fun a j u => (atCell j).mpr (a j u)⟩

theorem rectangle_stable (α : Dynamics A) {c : ι → Cell} (hc : Apart c) (i : ι) :
    localGroup (cyl (c i)) ≤ pointStabilizer (α.append (tupleMotion b a hb ha ι))
      (inputEvent (inputs b a ι) A (rectangle c)) := by
  intro g hg
  let μ := inputs b a ι
  let s := tupleMotion b a hb ha ι
  change (α.append s).map g (inputEvent μ A _) = inputEvent μ A _
  apply (present μ A).injective
  rw [Dynamics.append_read,inputEvent,OrderIso.apply_symm_apply,test_eq _ _ (rectangle_meas c),
    Motion.action_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => propext (rectangle_inside hc
    (Inside.inv (g := g) (L := cyl (c i)) hg) p.2)

include hb in
theorem choose_rectangle (p : Extension (inputs b a ι) A) (hp : p ≠ ⊥) :
    ∃ c : ι → Cell, Apart c ∧ p ⊓ inputEvent (inputs b a ι) A (rectangle c) ≠ ⊥ := by
  let μ := inputs b a ι
  obtain ⟨E,m,e⟩ := event_rep _ (present μ A p)
  by_contra! no
  have each (c : ι → Cell) : ∀ᶠ x in residual (Point A), ∀ᵐ y ∂μ,
      Apart c → y ∈ rectangle c → (x,y) ∉ E := by
    by_cases hc : Apart c
    · have h := congrArg (present μ A) (no c hc)
      rw [InfHomClass.map_inf,BotHomClass.map_bot,← e,inputEvent,OrderIso.apply_symm_apply,
        test_eq _ _ (rectangle_meas c)] at h
      have k := (event_le _ (hs := m.inter (measurable_snd (rectangle_meas c)))
        (ht := MeasurableSet.empty)).mp h.le
      exact (eventually_curry_iff.mp k).mono fun _ r => r.mono fun _ z _ a b => z ⟨b,a⟩
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ u => (hc u).elim
  apply hp
  apply (present μ A).injective
  rw [← e,BotHomClass.map_bot,← le_bot_iff]
  apply (event_le _ (ht := MeasurableSet.empty)).mpr
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_countable_forall.mpr each] with x hx
  filter_upwards [ae_all_iff.mpr hx,collision_free b a hb] with y hy inj
  obtain ⟨c,hc,mem⟩ := distinct_cells y inj
  exact hy c hc (fun i _ => mem i)

variable (F : Stages B A)

omit [IsDirectedOrder κ] in
theorem global_dense (h : LocalTuple b a hb ha F ι) :
    (F.append (tupleMotion b a hb ha ι)).DenseAt ⊤ ⊤ := by
  intro p hp _ inv
  let G := F.append (tupleMotion b a hb ha ι)
  obtain ⟨c,hc,ne⟩ := choose_rectangle b a hb p hp
  let q := p ⊓ inputEvent (inputs b a ι) A (rectangle c)
  let H := pointStabilizer G.act q
  have le (i : ι) : localGroup (cyl (c i)) ≤ H := by
    intro g hg
    have k := rectangle_stable b a hb ha F.act hc i hg
    change G.act.map g (inputEvent _ _ _) = _ at k
    change G.act.map g q = q
    unfold q
    rw [InfHomClass.map_inf,k,show G.act.map g p = p from inv g trivial]
  obtain ⟨z,old,nz,l⟩ := h.2 c hc H le q ne inf_le_right (fun _ hg => hg)
  exact ⟨z,old,nz,l.trans inf_le_left⟩

theorem finite_fixed_rectangles (comp : Compresses (law b a) F.act)
    (dense : ∀ v, v ≠ ⊥ → ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v)
    (p : Extension (inputs b a ι) A) (ne : p ≠ ⊥)
    (fix : ∀ g, (F.act.append (tupleMotion b a hb ha ι)).map g p = p) :
    ∃ j, ∃ z : Extension (inputs b a ι) (B j), ∃ w ∈ F.masks,
      (∀ g, ((F.early j).append (tupleMotion b a hb ha ι)).map g z = z) ∧
      rebase _ (F.emb j) z ⊓ extend _ A w ≠ ⊥ ∧ rebase _ (F.emb j) z ⊓ extend _ A w ≤ p := by
  have h := global_dense b a hb ha F (finite_local b a hb ha F comp dense (ι := ι))
  obtain ⟨j,z,_,⟨w,hw,rfl⟩,hz,n,l⟩ := h.fixed ne le_top (fun g _ => fix g)
  exact ⟨j,z,w,hw,fun g => hz g trivial,n,l⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
