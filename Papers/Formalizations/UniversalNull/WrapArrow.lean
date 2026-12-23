import Formalizations.UniversalNull.ChildDiagram

/-! The square over an identity section is automatic. For the
wrapper at a sampling mark check the additional paths through that
mark and use the old child squares for the remaining incidences. -/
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

variable {L : Type u} (P : CutMark s L) {V : Diagram s G (P.A Unit)}
    (b : DiagramBase V P.Y) (eq : b.start = P.turn)

theorem identity_mass (p : Over (CompleteLatticeHom.id Q)) (x : Q) :
    ∀ᶠ w in residual (Point Q), p.val w x = (traceSet x).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  have a := p.property.truth (CompleteLatticeHom.id Q).toBoundedLatticeHom
    (Relative.proj_gc _) x
  filter_upwards [a,p.property.support x] with w h m
  have i : project (CompleteLatticeHom.id Q) x = x := project_map _ Function.injective_id x
  rw [i] at m
  by_cases t : w x
  · simpa [traceSet,t] using (show p.val w x = 1 from h t)
  have k : p.val w x = 0 := le_antisymm (not_lt.mp (mt m.mp t)) bot_le
  simp [k,traceSet,t]

theorem Endpoint.ids (u : Endpoint Q R) :
    (Endpoint.ident Q).Lifts (Endpoint.ident R) u u := by
  refine ⟨Function.injective_id,Function.injective_id,u.inj,u.inj,fun _ => rfl,?_,?_⟩
  · intro z
    have k {A : Type u} [CompleteBooleanAlgebra A] (a : A) :
        project (CompleteLatticeHom.id A) a = a :=
      project_map _ Function.injective_id a
    exact (k (u.map z)).trans (congrArg u.map (k z)).symm
  intro p
  let q := Classical.choice (Endpoint.strict_id R)
  refine ⟨q,fun x => ?_⟩
  filter_upwards [identity_mass q (u.map x),
    (residual_pull u.map.toBoundedLatticeHom _ (Relative.proj_gc u.map)).eventually
      (identity_mass p x)] with w a h
  exact a.trans h.symm

variable {P} {T : CutMark s L} {U : Diagram s G (T.A Unit)}
    (c : DiagramBase U T.Y) (eq' : c.start = T.turn)

def CutMap.wrap (m : CutMap P T) (k : DiagramMap V U)
    (out : k.out = m.a) (ab : Absolute m.y.map)
    (root : P.turn.Lifts T.turn m.y m.a)
    (ends : ∀ i, (b.a i).Lifts (c.a i) m.y (k.mark i).a) :
    DiagramMap (P.wrap b eq) (T.wrap c eq') where
  out := m.y
  mark
    | none => m
    | some i => k.mark i
  main := by rintro (⟨⟩|i) a; exact m.y.ids; exact False.elim a
  seen := by
    rintro (⟨⟩|e) (⟨⟩|i) a
    · exact root
    · have t := k.main i a
      rw [out] at t
      exact t
    · exact ends e
    exact k.seen e i a
  root := ab
  ends := by
    rintro (⟨⟩|i)
    · have t := k.root
      rw [out] at t
      exact t
    exact k.ends i

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
