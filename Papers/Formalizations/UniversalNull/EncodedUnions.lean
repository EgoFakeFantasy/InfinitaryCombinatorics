import Formalizations.UniversalNull.CutTable
import Formalizations.UniversalNull.BooleanSeparation

/-! For the internal application, require each input to be null
only for codes that actually supply all rational comparisons.
The sampler provides such a code on the very same algebra. -/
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

def RealFamily.CutNull {M : Type*} [CompleteBooleanAlgebra M]
    (A : RealFamily M) (v : M) :=
  ∀ t : CutTable M, t.Valid ⊤ → A.NullAt t.bounds v

theorem Prep.extend_cuts (p : Prep s Ω) (l : CutTable p.Q) (h : l.Valid ⊤) :
    ∃ b : CutTable (Completion (Joint s Ω)), b.Valid ⊤ ∧ p.ReadBound b.bounds l.bounds := by
  let t : CutTable (Completion (Joint s Ω)) := ⟨fun W a => p.cell (l.val W a)⟩
  have d : t.Valid p.zone := by
    filter_upwards [p.residual_local h] with w g z
    exact g z (by simp)
  obtain ⟨b,e,u⟩ := t.patch d
  refine ⟨b,e,fun j W => ?_⟩
  exact (u W (precision j)).trans (inf_eq_right.mpr (p.cell_zone _))

theorem Prep.Captures.excludes_cuts (room : Room Ω) (read : p.Read B v) (n : v ≠ ⊥)
    (count : J.Countable)
    (a : ∀ᶠ w in residual (Point p.Q), NoAtoms ((bits s.b).map (ν.val w)))
    (cap : p.Captures (RealFamily.part Y J) v ν)
    (null : ∀ i : J, (Y i).CutNull B) : False := by
  obtain ⟨b,d,m⟩ := ν.cut_table (bits s.b) a
  obtain ⟨u,o,r⟩ := p.extend_cuts b d
  exact cap.no_hulls room read n count m r (fun i => null i u o)

include c in
theorem WideOrder.cut_union (n : EnoughTables s κ)
    (h : ∀ i, (Y i).CutNull B) : (RealFamily.union Y).CutNull B := by
  intro u d
  apply RealFamily.null_of_no_escape u.bounds d.diffuse
  intro t l e
  by_contra k
  choose U g j using fun i => (h i u d).mono l
  obtain ⟨p,v,r,z,J,a,ν,m,cap⟩ := c.capture n k U g j e
  exact cap.excludes_cuts (room_of_cof c.large) z r a m
    (fun i b o => (h i b o).mono l)

theorem final_cut_union (Z : Label.{u+1} → RealFamily FinalAlgebra.{u}) (v : FinalAlgebra.{u})
    (h : ∀ i, (Z i).CutNull v) : (RealFamily.union Z).CutNull v :=
  (index_wide fairLaw).cut_union (enough_tables fairLaw) h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
