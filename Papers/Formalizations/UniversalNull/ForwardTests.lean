import Formalizations.UniversalNull.RowIdentity
import Formalizations.UniversalNull.TableDecisions
import Formalizations.UniversalNull.MountedReadings

/-! Compute both sides of the forward sampler equation on clopen
row tests. The old side uses the recomputed law on the whole tuple. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

def pinTest (I J : Type) (P : I → I ⊕ J → Prop) (Q : J → I ⊕ J → Prop) :=
  (∀ i, P i (.inl i)) ∧ ∀ j, Q j (.inr j)

def installHom {F : Type} {c : F → Cell} {ν : Measure Input}
    (s : Installed Z ν c) (e : ForestBA Z ≃o events (residual (World Z))) :
    BoundedLatticeHom (ForestBA Z) (MountBA Z F) :=
  s.state.comp (.ofClass e)

theorem tuple_read (d : ℕ → Cell) (p : Rows Z I) (q : Rows Z J)
    (v : World Z) (y : (I → Input) × (J → Input)) :
    reads v (pinTuple I J d y) (sumRow p q).val ↔
      reads v y.1 p.val ∧ reads v (rekeyMany d y.2) q.val := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  rintro ⟨a,b⟩ (i|j)
  · exact a i
  exact b j

open MassOp
variable [Nonempty Z] [CompactSpace Z] {F : Type} [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension (inputs b a (I ⊕ J)) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}
    {V : CompleteLatticeHom (RowBA Z (F ⊕ J)) (Extension (inputs b a J) (MountBA Z F))}
    {c : F → Cell} (s : Installed Z (law b a) c) (f : I ↪ F)

theorem pin_mass_read (hi : Sampling b a hb ha e α i)
    (U : Reading (readBack e)) (p : Rows Z I) (q : Rows Z J)
    {H : Set (J → Input)} (mH : MeasurableSet H) :
    massAt ((pinLaw b (c ∘ f)).prod (inputs b a J)) (univ ×ˢ H)
      (pinImage b a hb ha (c ∘ f) J s.d _ (i (cone (sumRow p q)))) =
    U.value (pinMass s (sumRow p q).val (pinLaw b (c ∘ f)) (inputs b a J) H (pinTest I J)) := by
  have h := onSpace_input e (pin_meas s.d) (pin_ns (J := J) b a hb ha (c ∘ f) s.d)
    (i (cone (sumRow p q))) (measurable_reads _) (hi.cone_eq (sumRow p q))
  refine (onSpace_mass e _ U _ _ h (MeasurableSet.univ.prod mH)).trans ?_
  apply congrArg U.value
  funext v
  unfold pinMass
  apply congrArg ((pinLaw b (c ∘ f)).prod (inputs b a J))
  ext y
  change (y.1 ∈ univ ∧ y.2 ∈ H) ∧ reads v (pinTuple I J s.d y) (sumRow p q).val ↔
    y.2 ∈ H ∧ reads v y.1 p.val ∧ reads v (rekeyMany s.d y.2) q.val
  rw [tuple_read, and_iff_right (mem_univ y.1)]

theorem mounted_mass (hj : Sampling b a hb ha e α j)
    (hv : ReadsOn b a hb ha α j V) (U : Reading (readBack e))
    (p : Rows Z I) (q : Rows Z J) {H : Set (J → Input)} (mH : MeasurableSet H) :
    massAt (inputs b a J) H
      (V (rowsMap (f.sumMap (Function.Embedding.refl J)) (cone (sumRow p q)))) =
      (cutOp (labelCol Z F (rowsMap f (cone p)))).run
        ((along (groundCol Z F).toBoundedLatticeHom).run
          (U.value (fun x => inputs b a J {y | y ∈ H ∧ reads x y q.val}))) := by
  rw [← sum_cone,InfHomClass.map_inf,rows_left,rows_right,rows_id,
    InfHomClass.map_inf,hv.pin,hv.extra,inf_comm,mass_cut,mass_lift _ mH,
    onSpace_mass e _ U _ (measurable_reads _) (hj.cone_eq q) mH]
  rfl

theorem installed_value {ν : Measure Input} (w : Installed Z ν c)
    (U : Reading (readBack e)) (x : Point (MountBA Z F))
    {m : World Z → ℝ≥0∞} (me : Measurable m) {r : ℝ≥0∞}
    (h : ∀ D : Set ℝ≥0∞, ∀ d : MeasurableSet (m ⁻¹' D),
      r ∈ D → x (w.state (event _ _ d))) :
    (along (installHom w e)).run (U.value m) x = r := by
  let R := m ⁻¹' {r}
  have mr : MeasurableSet R := me (measurableSet_singleton _)
  apply value_of_mem U mr _ (fun _ hz => hz)
  change x (w.state (e (e.symm (event _ R mr))))
  rw [e.apply_symm_apply]
  exact h {r} mr rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
