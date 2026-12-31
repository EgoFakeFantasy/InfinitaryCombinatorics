import Formalizations.UniversalNull.DiffuseBounds
import Formalizations.UniversalNull.BoundedReading

/-! Pull a terminal Stone point back on a preparation zone.
Residual statements pull back even though the local map takes
the top element to the zone rather than to the global top. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {B C : Completion (Joint s Ω)}

variable {x y : ℕ → Completion (Joint s Ω)} {a b : ℕ → p.Q}


variable {u₀ : WindowBound (Completion (Joint s Ω))} {u₁ : WindowBound p.Q}

def Prep.localPoint (p : Prep s Ω) (w : Point (Completion (Joint s Ω))) (z : w p.zone) :
    Point p.Q where
  toFun a := w (p.cell a)
  map_sup' a b := by rw [p.cell_sup,SupHomClass.map_sup]
  map_inf' a b := by rw [p.cell_inf,InfHomClass.map_inf]
  map_bot' := by rw [p.cell_bot,BotHomClass.map_bot]
  map_top' := by rw [p.cell_top]; exact propext (iff_true_intro z)

theorem Prep.open_local (p : Prep s Ω) {S : Set (Point p.Q)}
    (op : IsOpen S) (d : Dense S) :
    ∀ᶠ w in residual (Point (Completion (Joint s Ω))), ∀ z : w p.zone,
      p.localPoint w z ∈ S := by
  let I := {a : p.Q // traceSet a ⊆ S}
  have k : (⨆ i : I, i.val) = ⊤ := by
    apply top_unique
    apply (trace_residual_le _ _).mp
    filter_upwards [residual_of_dense_open op d] with x hx _
    obtain ⟨a,ha,m⟩ := op x hx
    exact (trace_le _ _).mpr (le_iSup (fun i : I => i.val) ⟨a,m⟩) ha
  filter_upwards [stone_exists (fun i : I => p.cell i.val)] with w e z
  rw [← p.cell_iSup,k,p.cell_top] at e
  obtain ⟨i,h⟩ := e.mp z
  exact i.property (show p.localPoint w z i.val from h)

theorem Prep.residual_local (p : Prep s Ω) {P : Point p.Q → Prop}
    (e : ∀ᶠ x in residual (Point p.Q), P x) :
    ∀ᶠ w in residual (Point (Completion (Joint s Ω))), ∀ z : w p.zone,
      P (p.localPoint w z) := by
  obtain ⟨S,o,d,t,g⟩ := mem_residual_iff.mp e
  letI := t.to_subtype
  filter_upwards [eventually_countable_forall.mpr fun i : S =>
    p.open_local (o _ i.property) (d _ i.property)] with w h z
  exact g (mem_sInter.mpr fun T u => h ⟨T,u⟩ z)

theorem Prep.Read.point {a : p.Q} (e : p.Read B a)
    (w : Point (Completion (Joint s Ω))) (z : w p.zone) :
    w B ↔ p.localPoint w z a := by
  change w B ↔ w (p.cell a)
  rw [← e,InfHomClass.map_inf]
  exact (and_iff_right z).symm

theorem Prep.extend_bound (p : Prep s Ω) (l : WindowBound p.Q) (h : l.Diffuse) :
    ∃ b : WindowBound (Completion (Joint s Ω)), b.Diffuse ∧ p.ReadBound b l := by
  let e := WindowBound.constant (Completion (Joint s Ω)) (bits s.b)
  let b : WindowBound (Completion (Joint s Ω)) :=
    ⟨fun j W => p.cell (l.allow j W) ⊔ p.zoneᶜ ⊓ e.allow j W⟩
  have r : p.ReadBound b l := by
    intro j W
    change p.zone ⊓ (p.cell _ ⊔ p.zoneᶜ ⊓ _) = _
    rw [inf_sup_left,inf_eq_right.mpr (p.cell_zone _),← inf_assoc,
      inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]
  refine ⟨b,?_,r⟩
  filter_upwards [p.residual_local h] with w t
  by_cases z : w p.zone
  · obtain ⟨μ,o,d,k⟩ := t z
    exact ⟨μ,o,d,fun j W => ((r j W).point w z).trans (k j W)⟩
  refine ⟨bits s.b,inferInstance,?_,fun j W => ?_⟩
  · letI := bits_no_point s.b s.a s.hb s.ha
    simpa using Transport.atomless_map (bits s.b) univ (by simp) id measurable_id Function.injective_id.injOn
  have n : ¬ w (p.cell (l.allow j W)) :=
    fun u => z ((trace_le _ _).mpr (p.cell_zone _) u)
  change w (p.cell _ ⊔ p.zoneᶜ ⊓ e.allow j W) ↔ _
  rw [SupHomClass.map_sup,InfHomClass.map_inf,map_compl']
  change (w (p.cell _) ∨ (¬ w p.zone) ∧ w (e.allow j W)) ↔ _
  rw [or_iff_right n,and_iff_right z]
  exact WindowBound.constant_reads _ _ _ _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
