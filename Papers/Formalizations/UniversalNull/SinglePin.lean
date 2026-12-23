import Formalizations.UniversalNull.InitialForward
import Formalizations.UniversalNull.InitialReverse
import Formalizations.UniversalNull.GeneralQuotients

/-! On the one-position column the installed state forces the entire
cylinder to read its current label. Continuity extends this assertion
from clopen labels to the whole row algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem pin_dense {P A : Type u} [Preorder P] [CompleteBooleanAlgebra A]
    (j : CompleteLatticeHom (Completion P) A) (p : Point A → Completion P → ℝ≥0∞)
    (hp : ∀ x, Charge (p x)) (c : ∀ t, Continuous (fun x => p x t))
    (pin : ∀ q, ∀ x : Point A, x (j (cone q)) → p x (cone q) = 1)
    (t) (x : Point A) (h : x (j t)) : p x t = 1 := by
  by_contra no
  have op : IsOpen {y | p y t ≠ 1} := (isClosed_eq (c t) continuous_const).isOpen_compl
  obtain ⟨d,hd,sub⟩ := ((trace_open (j t)).inter op) x ⟨h,no⟩
  have ld : d ≤ j t := (trace_le _ _).mp fun _ k => (sub k).1
  have n : t ⊓ project j d ≠ ⊥ := by
    intro zero
    have eq := (project_inf_eq_bot j).mp zero
    rw [inf_eq_right.mpr ld] at eq
    simp [traceSet,eq] at hd
  obtain ⟨_,⟨q,rfl⟩,le⟩ := cone_dense.2 _ n
  have hit : j (cone q) ⊓ d ≠ ⊥ := by
    intro zero
    have eq := (project_inf_eq_bot j).mpr zero
    rw [inf_eq_left.mpr (le.trans inf_le_right)] at eq
    exact cone_pos _ eq
  obtain ⟨y,hy⟩ := point_of_pos hit
  rw [InfHomClass.map_inf] at hy
  exact (sub hy.2).2 (le_antisymm (((hp y).mono le_top).trans_eq (hp y).2.1)
    ((pin q y hy.1).ge.trans ((hp y).mono (le.trans inf_le_left))))

def onlyAt (i : I) : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

variable [Nonempty Z]

theorem installed_mark {ν : Measure Input} {c : I → Cell} (s : Installed Z ν c) (i : I)
    (p : Rows Z Unit) :
    mountMap (onlyAt i) (labelCol Z Unit (cone p)) ≤
      s.state (old ⟨mark (p.val ()) (c i),mark_open _ _⟩) := by
  let u : OpenPos Z := ⟨univ,isOpen_univ,
    ⟨⟨fun _ => Classical.arbitrary Z⟩,mem_univ _⟩⟩
  have full : cone u = ⊤ := by
    apply top_unique
    apply (cone_span _).2
    rintro _ ⟨_,w,rfl⟩
    exact cone_mono (subset_univ _)
  let w : Mounted Z I := (u,fillRow (onlyAt i) p)
  have eq : cone w = labelCol Z I (cone (fillRow (onlyAt i) p)) := by
    rw [← mount_cone w]
    change groundCol Z I (cone u) ⊓ _ = _
    rw [full,TopHomClass.map_top,top_inf_eq]
  rw [mount_label,rows_cone,← eq]
  apply s.realize
  intro x _ z hz y hy
  rw [s.pin x z i y hy]
  have a := hz ((onlyAt i) ())
  change z i ∈ ((replaceRow (onlyAt i) p (rowUnit Z I)).val ((onlyAt i) ())).val at a
  rwa [replaced] at a

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

def singleEquiv := (MeasurableEquiv.funUnique Unit Input).symm

theorem single_law : MeasurePreserving singleEquiv (law b a) (inputs b a Unit) :=
  MeasurePreserving.symm _ (measurePreserving_funUnique (law b a) Unit)

def singleIso (Y : Type u) [CompleteBooleanAlgebra Y] :
    Extension (inputs b a Unit) Y ≃o Rand (law b a) Y :=
  (renameInput (single_law b a) Y).trans (present (law b a) Y)

variable (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {j : CompleteLatticeHom (RowBA Z Unit) (Extension (inputs b a Unit) (ForestBA Z))}
    (samp : Sampling b a hb ha e α j)
    {c : I → Cell} (s : Installed Z (law b a) c)
    (D : NameIntegral (booleanState (installHom s e)))

include samp in
theorem slot_cone (i : I) (p : Rows Z Unit) (x : Point (MountBA Z I))
    (hx : x (mountMap (onlyAt i) (labelCol Z Unit (cone p)))) :
    slotName (distribution (law b a) _) D (cyl (c i)) x
      (singleIso b a _ (j (cone p))) = 1 := by
  obtain ⟨U⟩ := reading_exists (readBack e)
  let v := renameInput (single_law b a) _ (j (cone p))
  let B := cyl (c i)
  have hv := onSpace_input e singleEquiv.measurable (single_law b a).quasiMeasurePreserving
    (j (cone p)) (measurable_reads _) (samp.cone_eq p)
  have h : (MassOp.along (installHom s e)).run (massAt (law b a) B v) x = law b a B := by
    rw [onSpace_mass e _ U v _ hv (cyl_measurable _)]
    let S := mark (p.val ()) (c i)
    have m : MeasurableSet S := (mark_open _ _).measurableSet
    have val : stonePull (installHom s e) x (readBack e (event _ S m)) := by
      change x (s.state (e (e.symm (event _ S m))))
      rw [e.apply_symm_apply]
      exact (trace_le _ _).mpr (installed_mark s i p) hx
    apply value_of_mem U m val
    intro y hy
    apply congrArg (law b a)
    apply inter_eq_left.mpr
    intro z hz
    exact fun _ => ⟨c i,hz,hy⟩
  have pos : law b a B ≠ 0 := fun z => (mass_pos b a hb ha (c i)).ne'
    ((measureReal_eq_zero_iff).mpr z)
  have eval := (congrFun (eval_mass (installHom s e) D B v) x).trans h
  unfold massAt at eval
  rw [integrate_trace] at eval
  unfold slotName Law.slot
  rw [D.hom x _ (ENNReal.inv_ne_top.mpr pos)]
  exact (congrArg (fun z => (law b a B)⁻¹ * z) eval).trans
    (ENNReal.inv_mul_cancel pos (measure_ne_top _ _))


include samp in
theorem slot_pin (i : I) (t : RowBA Z Unit) (x : Point (MountBA Z I))
    (hx : x (mountMap (onlyAt i) (labelCol Z Unit t))) :
    slotName (distribution (law b a) _) D (cyl (c i)) x
      (singleIso b a _ (j t)) = 1 := by
  let K := (mountMap (Z := Z) (onlyAt i)).comp (labelCol Z Unit)
  let P := distribution (law b a) (ForestBA Z)
  let L : BoundedLatticeHom (RowBA Z Unit) (Rand (law b a) (ForestBA Z)) :=
    (show BoundedLatticeHom _ _ from singleIso b a (ForestBA Z)).comp j.toBoundedLatticeHom
  let p (x : Point (MountBA Z I)) (t : RowBA Z Unit) := slotName P D (cyl (c i)) x (L t)
  have pos : law b a (cyl (c i)) ≠ 0 :=
    fun z => (mass_pos b a hb ha (c i)).ne' ((measureReal_eq_zero_iff).mpr z)
  have ch (x) : Charge (p x) := (average_charge (D.op x) (D.unit x)
    _ (P.slot_charge (cyl_measurable _) pos)).pull L
  exact pin_dense K p ch (fun y => D.cont _) (slot_cone b a hb ha samp s D i) t x hx

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
