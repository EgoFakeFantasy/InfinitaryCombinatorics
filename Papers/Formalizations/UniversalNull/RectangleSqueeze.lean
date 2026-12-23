import Formalizations.UniversalNull.JointReadings

/-! Only rectangular identities are needed for arbitrary joint events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set DiagonalDensity

variable {X Ω A : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] [CompleteBooleanAlgebra A]
    (H : Set Ω) (mh : MeasurableSet H)
    (j : BoundedLatticeHom A (events ((residual X).curry (ae ν))))
    (pres : ∀ s, IsLUB (j '' s) (j (sSup s)))
    (D : Set A) (zero : ⊥ ∈ D) (one : ⊤ ∈ D)
    (inter : ∀ u ∈ D, ∀ v ∈ D, u ⊓ v ∈ D)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (p : A → X → ℝ) (mp : ∀ a, Measurable (p a))
    (inc : ∀ a b, a ≤ b → ∀ᶠ x in residual X, p a x ≤ p b x)

inductive FiniteJoin {B : Type*} [BooleanAlgebra B] (R : Set B) : B → Prop
  | basic {r} : r ∈ R → FiniteJoin R r
  | append {r s} : r ∈ R → FiniteJoin R s → FiniteJoin R (r ⊔ s)

theorem FiniteJoin.join {u v : A} (h : FiniteJoin D u) (k : FiniteJoin D v) :
    FiniteJoin D (u ⊔ v) := by
  induction h with
  | basic a => exact .append a k
  | append a _ ih => rw [sup_assoc]; exact .append a ih

theorem fibre_equal {V W : Set (X × Ω)} {mv : MeasurableSet V} {mw : MeasurableSet W}
    (e : event ((residual X).curry (ae ν)) _ mv = event _ _ mw) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) = (ν.restrict H).real (fibre W x) := by
  filter_upwards [eventually_curry_iff.mp ((event_le _).mp e.le),
    eventually_curry_iff.mp ((event_le _).mp e.ge)] with x h k
  apply measureReal_congr
  apply ae_restrict_of_ae
  apply eventuallyEqSet_iff.mpr
  filter_upwards [h,k] with y a b
  exact ⟨a,b⟩

include mh pres zero one inter dense mp inc in
theorem squeeze_rectangles
    (comp : ∀ a, ∀ᶠ x in residual X, p aᶜ x = (ν.restrict H).real univ - p a x)
    (val : ∀ a b, ∀ᶠ x in residual X, p (a ⊔ b) x + p (a ⊓ b) x = p a x + p b x)
    (rect : ∀ d ∈ D, ∃ E, ∃ me : MeasurableSet E, event _ E me = j d ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = p d x)
    (a : A) (V : Set (X × Ω)) (mv : MeasurableSet V) (ev : event _ V mv = j a) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) = p a x := by
  let good := fun d => ∀ E, ∀ me : MeasurableSet E, event _ E me = j d →
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = p d x
  have base (d) (h : d ∈ D) : good d := by
    obtain ⟨E,m,e,h⟩ := rect _ h
    intro W w k
    filter_upwards [fibre_equal ν H (k.trans e.symm),h] with x hx a
    exact hx.trans a
  have merge (d e : A) (hd : good d) (he : good e) (hi : good (d ⊓ e)) : good (d ⊔ e) := by
    obtain ⟨S,ms,es⟩ := event_rep _ (j d)
    obtain ⟨T,mt,et⟩ := event_rep _ (j e)
    have meet : event _ _ (ms.inter mt) = j (d ⊓ e) := by rw [InfHomClass.map_inf,← es,← et]; rfl
    have join : event _ _ (ms.union mt) = j (d ⊔ e) := by rw [SupHomClass.map_sup,← es,← et]; rfl
    intro W w k
    filter_upwards [fibre_equal ν H (k.trans join.symm),hd S ms es,he T mt et,
      hi _ _ meet,val d e] with x r s t u v
    have m := measureReal_union_add_inter (μ := ν.restrict H) (s := fibre S x)
      (show MeasurableSet (fibre T x) from mt.preimage measurable_prodMk_left)
    change (ν.restrict H).real (fibre (S ∪ T) x) + (ν.restrict H).real (fibre (S ∩ T) x) = _ at m
    rw [u,s,t] at m
    exact r.trans (add_right_cancel (m.trans v.symm))
  have all (d) (h : FiniteJoin D d) : ∀ r ∈ D, good (d ⊓ r) := by
    induction h with
    | basic h => exact fun _ k => base _ (inter _ h _ k)
    | @append a b ha _ ih =>
      intro r hr
      rw [inf_sup_right]
      apply merge _ _ (base _ (inter _ ha _ hr)) (ih r hr)
      rw [inf_inf_inf_comm,inf_idem,inf_comm a b,inf_assoc]
      exact ih _ (inter _ ha _ hr)
  apply squeeze_joint ν H mh j pres {d | FiniteJoin D d} (FiniteJoin.basic zero)
    (fun _ u _ v => FiniteJoin.join D u v) _ p mp inc _ comp a V mv ev
  · intro x hx
    obtain ⟨d,hd,h,le⟩ := dense x hx
    exact ⟨d,FiniteJoin.basic hd,h,le⟩
  intro d hd
  simpa using all d hd ⊤ one

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
