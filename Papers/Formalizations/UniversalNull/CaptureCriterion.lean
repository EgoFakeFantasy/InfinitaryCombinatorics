import Formalizations.UniversalNull.SamplerCapture

/-! A positive Boolean counterexample for the union gives a
single atomless sampler capturing one fixed countable part. -/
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

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q r : Prep s Ω} {B D₀ : Completion (Joint s Ω)}
    {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}

theorem Prep.read_positive (room : Room Ω) (pos : B ≠ ⊥) :
    ∃ p : Prep s Ω, ∃ v : p.Q, v ≠ ⊥ ∧ p.Read B v := by
  obtain ⟨_,⟨x,rfl⟩,le⟩ := cone_dense.2 _ pos
  obtain ⟨q,h,u,d⟩ := Prep.read_dense room B x.base
  refine ⟨q,u,?_,d⟩
  have l := (x.base.read_cell x.val).up h
  have g := l.mono d (x.cell_val.le.trans le)
  exact fun k => (Prep.up h).pos_map x.pos (bot_unique (g.trans k.le))

theorem Prep.zones (p q : Prep s Ω) (h : p.zone ⊓ q.zone ≠ ⊥) :
    ∃ r : Prep s Ω, r ≤ p ∧ r ≤ q := by
  obtain ⟨x,k,l⟩ := cone_compat.mp (show cone p.unitJoint ⊓ cone q.unitJoint ≠ ⊥ from h)
  exact ⟨x.base,k.choose,l.choose⟩

theorem Prep.test_dense (room : Room Ω) {D : Completion (Joint s Ω)}
    (w : ∀ (p : Prep s Ω) (v : p.Q), v ≠ ⊥ → p.Read B v →
      ∃ q ≤ p, q.zone ⊓ B ≤ D) : B ≤ D := by
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra k
  obtain ⟨p,t,n,g⟩ := Prep.read_positive room k
  obtain ⟨r,h,v,l⟩ := Prep.read_dense room B p
  have a := g.up h
  have m := (Prep.up h).pos_map n
  have u := a.mono l inf_le_left
  obtain ⟨q,j,b⟩ := w r v (fun e => m (bot_unique (u.trans e.le))) l
  have d := g.up (j.trans h)
  have eq : q.zone ⊓ (B ⊓ Dᶜ) = ⊥ := by
    rw [← inf_assoc]
    exact bot_unique ((inf_le_inf_right _ b).trans inf_compl_eq_bot.le)
  exact (Prep.up (j.trans h)).pos_map n (d.unique (eq.trans q.cell_bot.symm))

include c in
theorem WideOrder.capture (n : EnoughTables s κ) (pos : B ≠ ⊥)
    (U : Label.{u} → BoundedHull (Completion (Joint s Ω)))
    {b₀ : WindowBound (Completion (Joint s Ω))} (common : ∀ i, (U i).bound = b₀)
    (inU : ∀ i y, B ⊓ (Y i).val y ≤ (U i).shell.belongs y)
    (e : (RealFamily.union Y).Evades b₀ B) :
    ∃ d : Prep s Ω, ∃ r : d.Q, r ≠ ⊥ ∧ d.Read B r ∧
      ∃ J : Set Label.{u}, J.Countable ∧ ∃ ν : CantorCode d.Q,
        (∀ᶠ x in residual (Point d.Q), NoAtoms ((bits s.b).map (ν.val x))) ∧
        d.Captures (RealFamily.part Y J) r ν := by
  have room := room_of_cof c.large
  obtain ⟨p,v,k,l⟩ := Prep.read_positive room pos
  let x (β : Ω) := Classical.choice (Prep.unbounded_witness c.large l U common inU e β)
  obtain ⟨L,A,C,M,f,t,δ,a⟩ := c.cohort n x
  obtain ⟨d,h,J,u,ν,r,g⟩ := a.captures room
  exact ⟨d,_,(Prep.up h).pos_map k,l.up h,J,u,ν,r,g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
