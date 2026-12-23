import Formalizations.UniversalNull.ReadableCharge

/-! Align uncountably many common-base equations without intersecting their residual sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    {A B W C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra W]
    [BooleanAlgebra C]

def limitPoint (F : Ultrafilter X) (v : X → Point W) : Point W where
  toFun := fun t => ∀ᶠ y in (F : Filter X), v y t
  map_top' := propext ⟨fun _ => trivial,fun _ => Eventually.of_forall fun y => by simp⟩
  map_bot' := propext ⟨fun h => by obtain ⟨y,hy⟩ := h.exists; simp at hy,False.elim⟩
  map_inf' a b := by
    simp only [InfHomClass.map_inf,inf_Prop_eq,eventually_and]
  map_sup' a b := by
    simp only [SupHomClass.map_sup,sup_Prop_eq,Ultrafilter.eventually_or]

theorem smooth_additive (U : X → Ultrafilter X)
    (fine : ∀ x, (U x : Filter X) ≤ residual X) (p : X → A → ℝ≥0∞)
    (zero : ∀ᶠ x in residual X, p x ⊥ = 0)
    (one : ∀ᶠ x in residual X, p x ⊤ = 1)
    (add : ∀ a b, a ⊓ b = ⊥ → ∀ᶠ x in residual X, p x (a ⊔ b) = p x a + p x b)
    (x : X) : Charge (fun a => smooth U (fun y => p y a) x) := by
  have cv := fun a => smooth_tendsto U (fun y => p y a) x
  refine ⟨tendsto_nhds_unique (cv _) (tendsto_const_nhds.congr'
    ((zero.filter_mono (fine x)).mono fun _ h => h.symm)),
    tendsto_nhds_unique (cv _) (tendsto_const_nhds.congr'
    ((one.filter_mono (fine x)).mono fun _ h => h.symm)),?_⟩
  exact fun a b d => tendsto_nhds_unique (cv _) (((cv a).add (cv b)).congr'
    (((add a b d).filter_mono (fine x)).mono fun _ h => h.symm))

open Classical in
theorem aligned_product (p : X → A → ℝ≥0∞) (hp : ∀ x, Charge (p x))
    (rp : ∀ a, Readable (fun x => p x a))
    (i : BoundedLatticeHom A B) (k : BoundedLatticeHom W B)
    (v : X → Point W)
    (rv : ∀ t, ∃ s : Set X, MeasurableSet s ∧ ∀ᶠ x in residual X, v x t ↔ x ∈ s)
    (f : BoundedLatticeHom C A) (g : BoundedLatticeHom C W)
    (π : W → C) (adj : GaloisConnection π g)
    (rect : ∀ a t, i a ⊓ k t = ⊥ → a ⊓ f (π t) = ⊥)
    (truth : ∀ u, ∀ᶠ x in residual X, v x (g u) → p x (f u) = 1) :
    ∃ q : X → B → ℝ≥0∞, (∀ x, Charge (q x)) ∧ (∀ b, Readable (fun x => q x b)) ∧
      (∀ a, ∀ᶠ x in residual X, q x (i a) = p x a) ∧
      ∀ a t, ∀ᶠ x in residual X, q x (i a ⊓ k t) = if v x t then p x a else 0 := by
  obtain ⟨U,fine,lift,fix⟩ := fine_filters X
  let l (x : X) (a : A) := smooth U (fun y => p y a) x
  let w (x : X) := limitPoint (U x) v
  have hl : ∀ x, Charge (l x) := smooth_additive U fine p
    (Eventually.of_forall fun x => (hp x).1) (Eventually.of_forall fun x => (hp x).2.1)
    (fun a b d => Eventually.of_forall fun x => (hp x).2.2 _ _ d)
  have el (a) : ∀ᶠ x in residual X, l x a = p x a := smooth_eq U fix (rp a)
  have ew (t) : ∀ᶠ x in residual X, w x t ↔ v x t := by
    obtain ⟨s,ms,es⟩ := rv t
    filter_upwards [fix s ms,es] with x ex hx
    change (∀ᶠ y in (U x : Filter X), v y t) ↔ v x t
    rw [hx,← ex]
    exact eventually_congr (es.filter_mono (fine x))
  have rw' (t) : ∃ s : Set X, MeasurableSet s ∧ ∀ᶠ x in residual X, w x t ↔ x ∈ s := by
    obtain ⟨s,ms,es⟩ := rv t
    exact ⟨s,ms,((ew t).and es).mono fun _ h => h.1.trans h.2⟩
  have agree (x u) (h : w x (g u)) : l x (f u) = 1 := by
    apply tendsto_nhds_unique (smooth_tendsto U (fun y => p y (f u)) x)
    apply tendsto_const_nhds.congr'
    change ∀ᶠ y in (U x : Filter X), v y (g u) at h
    filter_upwards [h,(truth u).filter_mono (fine x)] with y hy ey
    exact (ey hy).symm
  obtain ⟨q,hq,rq,old,cut⟩ := readable_product l hl (fun a => smooth_readable U lift _)
    i k w rw' f g π adj rect agree
  refine ⟨q,hq,rq,fun a => ((old a).and (el a)).mono fun _ h => h.1.trans h.2,fun a t => ?_⟩
  filter_upwards [cut a t,el a,ew t] with x h e r
  rw [h,e,r]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
