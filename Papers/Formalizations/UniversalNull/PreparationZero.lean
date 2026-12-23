import Formalizations.UniversalNull.PreparationOrder

/-! Initial diagrams and fresh naming of any good diagram. -/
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

def MarkSupport.empty (Ω : Type u) : MarkSupport Ω :=
  ⟨∅,fun _ h => False.elim h,(mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum⟩

def TagBook.empty (Ω Q : Type u) [CompleteBooleanAlgebra Q] : TagBook Ω Q :=
  ⟨∅,fun _ => ⊥,(mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum⟩

theorem Prep.supply (s : CutLaw) (h : Room Ω) (S : MarkSupport Ω)
    (V : Diagram s S.graph Q) (g : V.Good) :
    ∃ d : TagBook Ω Q, d.Full ∧ d.Sound V S.loc := by
  have t : (TagBook.empty Ω Q).Sound V S.loc := fun _ e => False.elim e
  obtain ⟨d,a,b,_⟩ := t.fill h S.node_size g.size
  exact ⟨d,a,b⟩

theorem Prep.exists_initial (s : CutLaw) (h : Room Ω) : Nonempty (Prep s Ω) := by
  let S := MarkSupport.empty Ω
  letI : IsEmpty S.nodes := ⟨fun i => i.property.1⟩
  let e : RouteMap S.graph Routes.empty :=
    ⟨isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩
  let D := (Diagram.empty s Seed.{u}).along e
  have sz : #Seed.{u} ≤ 𝔠 := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum
  have g : D.Good := (Diagram.empty_good s seed_charged sz).along e
  obtain ⟨d,a,b⟩ := Prep.supply s h S D g
  exact ⟨⟨S,Seed.{u},D,g,d,a,b⟩⟩

theorem Prep.extend_same (p : Prep s Ω) (h : Room Ω)
    {V : Diagram s p.support.graph Q} (g : V.Good)
    (m : DiagramMap p.diagram V) :
    ∃ d : TagBook Ω Q, ∃ a : d.Full, ∃ b : d.Sound V p.support.loc,
      let q : Prep s Ω := ⟨p.support,Q,V,g,d,a,b⟩
      ∃ e : q ≤ p, (Prep.up e).map = m.out.map := by
  obtain ⟨d,a,b,j⟩ := (TagBook.Sound.up _ p.sound m).fill h p.support.node_size g.size
  let q : Prep s Ω := ⟨p.support,Q,V,g,d,a,b⟩
  let w : PrepArrow p q := ⟨Subset.rfl,m,(TagBook.Maps.up _ _).trans j⟩
  exact ⟨d,a,b,⟨w⟩,congrArg Endpoint.map (PrepArrow.unique_top (Prep.arrow ⟨w⟩) w)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
