import Formalizations.UniversalNull.RandomSlots

/-! Uniform approximation for positive operators. Neither normality nor
countable additivity of a state is assumed. The estimates work for any
finite upper bound and each measure-space presentation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasureTheory
open scoped NNReal

structure MassOp (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  run : (X → ℝ≥0∞) → Y → ℝ≥0∞
  meas : ∀ {f}, Measurable f → Measurable (run f)
  mono : ∀ {f g}, f ≤ g → run f ≤ run g
  add : ∀ {f g}, Measurable f → Measurable g → run (f + g) = run f + run g
  scale : ∀ {r : ℝ≥0∞}, r ≠ ∞ → ∀ {f}, Measurable f →
    run (fun x => r * f x) = fun y => r * run f y
  const : ∀ r, run (fun _ => r) ≤ fun _ => r

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

namespace MassOp

def comp (P : MassOp Y Z) (Q : MassOp X Y) : MassOp X Z where
  run f := P.run (Q.run f)
  meas m := P.meas (Q.meas m)
  mono h := P.mono (Q.mono h)
  add m n := by rw [Q.add m n,P.add (Q.meas m) (Q.meas n)]
  scale := fun {_} r {_} m => by rw [Q.scale r m,P.scale r (Q.meas m)]
  const r := (P.mono (Q.const r)).trans (P.const r)

def pull {π : Y → X} (m : Measurable π) : MassOp X Y where
  run f y := f (π y)
  meas h := h.comp m
  mono h y := h (π y)
  add _ _ := rfl
  scale := fun {_} _ {_} _ => rfl
  const _ := le_rfl

def bit (s : Set X) := s.indicator (fun _ => (1 : ℝ≥0∞))

theorem bit_meas {s : Set X} (m : MeasurableSet s) : Measurable (bit s) :=
  measurable_const.indicator m

variable (P Q : MassOp X Y)

theorem bounded_le (tests : ∀ s, MeasurableSet s → P.run (bit s) = Q.run (bit s))
    {f : X → ℝ≥0∞} (m : Measurable f) {b : ℝ≥0∞} (hb : b ≠ ∞) (hf : ∀ x, f x ≤ b) :
    P.run f ≤ Q.run f := by
  intro y
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos fin
  clear fin
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_mul_gt (ENNReal.coe_ne_zero.mpr pos.ne') hb
  have lim : ∀ x, f x ≤ (n : ℝ≥0∞) * ε + ε := fun x =>
    (hf x).trans (hn.le.trans le_self_add)
  clear hf hn
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add] at lim
    exact ((P.mono (g := fun _ => ε) lim y).trans (P.const ε y)).trans le_add_self
  | succ n ih =>
    let s := {x | (ε : ℝ≥0∞) ≤ f x}
    have ms : MeasurableSet s := measurableSet_le measurable_const m
    let d := fun x => (ε : ℝ≥0∞) * bit s x
    have md : Measurable d := measurable_const.mul (bit_meas ms)
    have ed : P.run d = Q.run d := by
      unfold d
      rw [P.scale ENNReal.coe_ne_top (bit_meas ms),Q.scale ENNReal.coe_ne_top (bit_meas ms),tests s ms]
    have le (x) : d x ≤ f x := by
      by_cases h : x ∈ s
      · simpa only [d,bit,indicator_of_mem h,mul_one] using (show (ε : ℝ≥0∞) ≤ f x from h)
      simp [d,bit,h]
    have bound (x) : (f - d) x ≤ (n : ℝ≥0∞) * ε + ε := by
      rw [Pi.sub_apply]
      by_cases h : x ∈ s
      · apply tsub_le_iff_right.mpr
        simpa only [d,bit,indicator_of_mem h,mul_one,Nat.cast_succ,add_mul,one_mul] using lim x
      exact (tsub_le_self.trans (not_le.mp (show ¬ (ε : ℝ≥0∞) ≤ f x from h)).le).trans le_add_self
    have subm : Measurable (f - d) := m.sub md
    have eq : d + (f - d) = f := funext fun x => add_tsub_cancel_of_le (le x)
    have small := ih subm bound
    calc
      P.run f y = P.run d y + P.run (f - d) y := by
        rw [← Pi.add_apply,← P.add md subm,eq]
      _ ≤ Q.run d y + (Q.run (f - d) y + ε) := add_le_add (congrFun ed y).le small
      _ = Q.run f y + ε := by rw [← add_assoc,← Pi.add_apply,← Q.add md subm,eq]

theorem bounded (tests : ∀ s, MeasurableSet s → P.run (bit s) = Q.run (bit s))
    {f : X → ℝ≥0∞} (m : Measurable f) {b : ℝ≥0∞} (hb : b ≠ ∞) (hf : ∀ x, f x ≤ b) :
    P.run f = Q.run f :=
  le_antisymm (P.bounded_le Q tests m hb hf)
    (Q.bounded_le P (fun s h => (tests s h).symm) m hb hf)

end MassOp


variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
  {L : Filter X} {ρ : BoundedLatticeHom (events L) M}
  {p : Point M → A → ℝ≥0∞}

def Reading.massOp (V : Reading ρ) : MassOp X (Point M) where
  run := V.value
  meas _ := (V.continuous _).measurable
  mono h := V.mono (Eventually.of_forall h)
  add _ _ := map_add V.regular _ _
  scale := fun {_} h {_} _ => V.scale _ h
  const r := (V.const r).le

def NameIntegral.massOp (I : NameIntegral p) : MassOp (Point A) (Point M) where
  run f x := I.op x f
  meas _ := (I.cont _).measurable
  mono h x := RandomState.mono (I.op x) h
  add _ _ := funext fun x => map_add (I.op x) _ _
  scale := fun {_} h {_} _ => funext fun x => I.hom x _ h _
  const r x := (I.unit x r).le

namespace MassOp

theorem stone (P Q : MassOp (Point M) Y)
    (tests : ∀ a, P.run (bit (traceSet a)) = Q.run (bit (traceSet a)))
    {f : Point M → ℝ≥0∞} (cf : Continuous f) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hf : ∀ x, f x ≤ b) : P.run f = Q.run f := by
  obtain ⟨V⟩ := reading_exists (truthInv M)
  have law : ∀ s, MeasurableSet s → (P.comp V.massOp).run (bit s) =
      (Q.comp V.massOp).run (bit s) := by
    intro s ms
    change P.run (V.value (s.indicator (fun _ => 1))) = Q.run (V.value (s.indicator (fun _ => 1)))
    rw [V.indicator s ms]
    exact tests _
  have e := (P.comp V.massOp).bounded _ law cf.measurable hb hf
  change P.run (V.value f) = Q.run (V.value f) at e
  rwa [V.represent cf EventuallyEq.rfl] at e

def mask (s : Set X) (m : MeasurableSet s) : MassOp X X where
  run f := s.indicator f
  meas h := h.indicator m
  mono h x := by
    by_cases e : x ∈ s
    · simpa [e] using h x
    simp [e]
  add _ _ := by funext x; by_cases e : x ∈ s <;> simp [e]
  scale := fun {_} _ {_} _ => by funext x; by_cases e : x ∈ s <;> simp [e]
  const r x := by by_cases e : x ∈ s <;> simp [e]

theorem masked_bit (s : Set X) (m : MeasurableSet s) (t : Set X) :
    (mask s m).run (bit t) = bit (s ∩ t) := by
  funext x
  change s.indicator (t.indicator (fun _ => (1 : ℝ≥0∞))) x =
    (s ∩ t).indicator (fun _ => (1 : ℝ≥0∞)) x
  by_cases e : x ∈ s
  · rw [indicator_of_mem e]
    by_cases h : x ∈ t
    · rw [indicator_of_mem h,indicator_of_mem (show x ∈ s ∩ t from ⟨e,h⟩)]
    rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ s ∩ t from fun z => h z.2)]
  rw [indicator_of_notMem e,indicator_of_notMem (show x ∉ s ∩ t from fun z => e z.1)]


variable {Ω : Type*} [MeasurableSpace Ω]

def sectionOp (X : Type*) [MeasurableSpace X] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : Set Ω) : MassOp (X × Ω) X where
  run f x := ∫⁻ w in J, f (x,w) ∂μ
  meas m := m.lintegral_prod_right'
  mono h x := lintegral_mono fun w => h (x,w)
  add m _ := funext fun x => lintegral_add_left (m.comp measurable_prodMk_left) _
  scale := fun {_} h {_} _ => funext fun x => lintegral_const_mul' _ _ h
  const r x := by
    change (∫⁻ _ in J, r ∂μ) ≤ r
    rw [setLIntegral_const]
    exact (mul_le_mul_right prob_le_one r).trans (mul_one r).le

theorem section_bit (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Set Ω)
    {E : Set (X × Ω)} (m : MeasurableSet E) :
    (sectionOp X μ J).run (bit E) = fun x => μ (J ∩ fibre E x) := by
  funext x
  change (∫⁻ w in J, (fibre E x).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ) = _
  have mf : MeasurableSet (fibre E x) := measurable_prodMk_left m
  rw [lintegral_indicator mf,setLIntegral_const,one_mul,Measure.restrict_apply mf,inter_comm]

end MassOp

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
