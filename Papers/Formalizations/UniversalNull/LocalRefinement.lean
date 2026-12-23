import Formalizations.UniversalNull.TestHits

/-! The local induction step. Invariance under the older, disjoint
moves is used on the base cuts. Invariance under the new moves is
used on all the returning sections with one common group element. -/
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

variable {F : Stages B A} {H : Subgroup Move} {L : Set Input} {u : A}
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem moved_fibre {E : Set (Point A × Input)} (m : MeasurableSet E) (α : Dynamics A)
    (g : Move)
    (h : (α.append (inputMotion b a hb ha)).map g
      ((present (law b a) A).symm (event _ E m)) = (present (law b a) A).symm (event _ E m)) :
    ∀ᶠ x in residual (Point A), ∀ᵐ y ∂law b a,
      (movedPoint α g x,y) ∈ E ↔ (x,g • y) ∈ E := by
  let s := inputMotion b a hb ha
  have eq : event (order (law b a) A) _ (s.action_meas α.map g m) = event _ E m := h
  have ev := eventually_curry_iff.mp ((event_le _).mp eq.le)
  have eu := eventually_curry_iff.mp ((event_le _).mp eq.ge)
  filter_upwards [ev,eu] with x hx kx
  filter_upwards [(nonsingular b a hb ha g).eventually hx,
    (nonsingular b a hb ha g).eventually kx] with y hy ky
  have e : (movedPoint α g x,g⁻¹ • g • y) ∈ E ↔ (x,g • y) ∈ E := ⟨hy,ky⟩
  rwa [inv_smul_smul] at e

theorem fixed_away {E : Set (Point A × Input)} (m : MeasurableSet E) (α : Dynamics A)
    (sub : ∀ x, fibre E x ⊆ L) (sep : Away H L)
    (inv : Invariant (α.append (inputMotion b a hb ha)) H
      ((present (law b a) A).symm (event _ E m))) :
    FixedFibre (law b a) α H E := by
  intro g hg
  filter_upwards [moved_fibre b a hb ha m α g (inv g hg)] with x h
  filter_upwards [h] with y k
  apply k.trans
  constructor
  · intro t
    have e := sep _ (H.inv_mem hg) _ (sub x t)
    rw [inv_smul_smul] at e
    rwa [← e] at t
  intro t
  rwa [sep g hg _ (sub x t)]

theorem local_refine (d : F.DenseAt H u) (sep : Away H L) (reg : Region L)
    (comp : Compresses (law b a) F.act)
    {K : Set (Point A × Input)} (m : MeasurableSet K) (sub : ∀ x, fibre K x ⊆ L)
    (bd : event (order (law b a) A) K m ≤ base (law b a) A u)
    (ne : event (order (law b a) A) K m ≠ ⊥)
    (inv : Invariant (F.act.append (inputMotion b a hb ha)) (H ⊔ localGroup L)
      ((present (law b a) A).symm (event _ K m))) :
    ∃ z, (F.append (inputMotion b a hb ha)).Old z ∧ z ≠ ⊥ ∧
      z ≤ (present (law b a) A).symm (event _ K m) := by
  classical
  by_contra! no
  let s := inputMotion b a hb ha
  have fix := fixed_away b a hb ha m F.act sub sep
    (fun g hg => inv g ((show H ≤ H ⊔ localGroup L from le_sup_left) hg))
  obtain ⟨δ,v,pos,nv,le,hv,read⟩ := mass_piece _ m fix bd ne
  obtain ⟨j,t,w,hw,ht,nq,bnd⟩ := d.fixed nv le hv
  let q := F.emb j t ⊓ w
  have old : F.Old q := ⟨j,t,w,hw,rfl⟩
  have hq : Invariant F.act H q := by
    intro g hg
    unfold q
    rw [InfHomClass.map_inf,F.commute,ht g hg,F.stable w hw]
  obtain ⟨n,c,_,_,loss,ok⟩ := comp L reg q nq δ pos
  let W := returns F.act q L c
  have mw : MeasurableSet W := returns_meas _ _ _ _
  have large (g : Move) : ∀ᶠ x in residual (Point A), Inside L g → x (F.act.map g q) →
      δ < (law b a).real ((fun z => g • z) ⁻¹' fibre K x) := by
    by_cases k : Inside L g
    · have hg : g ∈ H ⊔ localGroup L :=
        (show localGroup L ≤ H ⊔ localGroup L from le_sup_right) k
      filter_upwards [moved_fibre b a hb ha m F.act g (inv g hg),
        (moved_residual F.act g).eventually read] with x hx kx
      intro _ xq
      have e : law b a (fibre K (movedPoint F.act g x)) =
          law b a ((fun z => g • z) ⁻¹' fibre K x) :=
        measure_congr hx
      have l := kx (OrderHomClass.mono (movedPoint F.act g x) bnd xq)
      unfold Measure.real at *
      rwa [e] at l
    exact Eventually.of_forall fun _ u => (k u).elim
  apply ok
  apply bot_unique
  apply (event_le _ (hs := mw) (ht := MeasurableSet.empty)).mpr
  apply eventually_curry_iff.mpr
  apply no_compression b a hb ha c loss (fibre K) (fun _ => measurable_prodMk_left m)
    sub (fibre W) (fun _ => measurable_prodMk_left mw)
  · intro i D mD k
    refine hits_of_no_old s d m fix bd ?_ (testSlot_meas _ i mw mD k) ?_
      (old.slot s L c i mD k)
    · intro z hz l
      exact by_contra fun k => (no z hz k) l
    intro g hg
    refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
    change y ∈ testSlot (law b a) i (fibre W (movedPoint F.act g x)) D k ↔
      y ∈ testSlot (law b a) i (fibre W x) D k
    unfold W
    rw [returns_invariant F.act sep hq c g hg x]
  filter_upwards [eventually_countable_forall.mpr large] with x hx
  refine Eventually.of_forall fun y hy => ?_
  apply Frequently.mono hy
  rintro d ⟨g,h,a⟩
  exact ⟨g,h,hx g h.1 a⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
