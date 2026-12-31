import Formalizations.UniversalNull.MeasureName
import Formalizations.UniversalNull.CaptureCriterion
import Formalizations.UniversalNull.ZoneMeasure

/-! Countably many universal-nullity assertions are incompatible
with the capture property. Read their hulls for the sampler law,
remove a summable collection of open levels, and use the compact
complement in an arbitrary further extension. -/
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

variable {J : Set Label.{u}} {ν : CantorCode p.Q}
    {U : J → BoundedHull (Completion (Joint s Ω))} {V : J → BoundedHull p.Q}

theorem Prep.Member.cover {x : ℕ → p.Q} (d : p.Member (RealFamily.part Y J) v x)
    (read : p.Read B v) (k : ∀ i, p.ReadBounded (U i) (V i))
    (z : ∀ i : J, ∀ y, B ⊓ (Y i).val y ≤ (U i).shell.belongs y) :
    v ≤ ⨆ i, (V i).shell.belongs x := by
  have l : p.cell v ≤ B ⊓ (⨆ i : J, (Y i).val (p.cell ∘ x)) := le_inf read.recover d
  rw [inf_iSup_eq] at l
  exact (p.read_cell v).mono
    (Prep.read_iSup fun i => (k i).1.member (fun n => p.read_cell (x n)))
    (l.trans (iSup_mono fun i => z i _))

theorem Prep.Member.excludes [Countable J] {x : ℕ → p.Q} (d : p.Member (RealFamily.part Y J) v x)
    (read : p.Read B v) (k : ∀ i, p.ReadBounded (U i) (V i))
    (z : ∀ i : J, ∀ y, B ⊓ (Y i).val y ≤ (U i).shell.belongs y)
    (e : J → ℕ) :
    v ⊓ inTree (excludedTree (fun i => (V i).shell) e) x = ⊥ := by
  rw [inf_comm]
  apply bot_unique
  apply (inf_le_inf_left _ (d.cover read k z)).trans
  rw [inf_iSup_eq]
  exact iSup_le fun i => (excluded_disjoint _ _ i x).le

theorem Prep.Captures.no_hulls (room : Room Ω) (read : p.Read B v) (n : v ≠ ⊥)
    (count : J.Countable)
    (cap : p.Captures (RealFamily.part Y J) v ν)
    {b : WindowBound p.Q} {u : WindowBound (Completion (Joint s Ω))}
    (m : ∀ᶠ w in residual (Point p.Q), b.Reads w ((bits s.b).map (ν.val w)))
    (r : p.ReadBound u b) (null : ∀ i : J, (Y i).NullAt u B) : False := by
  choose H l z using null
  letI := count.to_subtype
  have size : #J ≤ 𝔠 := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum
  obtain ⟨q,h,L,k⟩ := Prep.read_boundeds room size H p
  have eq (i : J) : (L i).bound = b.up (Prep.up h).map := by
    have e := (k i).2
    rw [l i] at e
    exact WindowBound.unique fun j W => (e j W).unique (r.up h j W)
  have g (i : J) : ∀ᶠ w in residual (Point q.Q),
      (L i).bound.Reads w ((bits s.b).map ((ν.up (Prep.up h).map).val w)) := by
    rw [eq]
    exact WindowBound.Reads.up m (Prep.up h).map
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat J
  let T := excludedTree (fun i => (L i).shell) e
  let t := (Prep.up h).map v
  have pos := CantorCode.excluded_positive (ν.up (Prep.up h).map) s.b L g inj t
  obtain ⟨D,j,x,y,f⟩ := cap q h T t ((Prep.up h).pos_map n) pos
  apply f
  unfold T t
  rw [excluded_push,Prep.up_apply]
  exact y.excludes (read.up (j.trans h)) (fun i => (k i).up j) z e

theorem Prep.Captures.impossible (room : Room Ω) (read : p.Read B v) (n : v ≠ ⊥)
    (count : J.Countable)
    (a : ∀ᶠ w in residual (Point p.Q), NoAtoms ((bits s.b).map (ν.val w)))
    (cap : p.Captures (RealFamily.part Y J) v ν)
    (null : ∀ i : J, (Y i).UniversallyNull B) : False := by
  obtain ⟨b,d,m⟩ := ν.comparisons (bits s.b) a
  obtain ⟨u,o,r⟩ := p.extend_bound b d
  exact cap.no_hulls room read n count m r (fun i => null i u o)

include c in
theorem WideOrder.no_escape (n : EnoughTables s κ)
    (null : ∀ i, (Y i).UniversallyNull B)
    {b : WindowBound (Completion (Joint s Ω))} (d : b.Diffuse)
    (e : (RealFamily.union Y).Evades b B) : B = ⊥ := by
  by_contra k
  choose U l g using fun i => null i b d
  obtain ⟨p,v,h,u,J,t,ν,a,cap⟩ := c.capture n k U l g e
  exact cap.impossible (room_of_cof c.large) u h t a (fun i => null i)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
