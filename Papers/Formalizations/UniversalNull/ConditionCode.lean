import Formalizations.UniversalNull.SmallTables
import Formalizations.UniversalNull.JointOrder

/-! Codes for the two-stage conditions remember which names are in
the tag domain and the specific positive Boolean element. Equal codes
yield arrows in both directions with exactly the prescribed top map. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

variable {s : CutLaw} {Ω : Type} [LinearOrder Ω]

abbrev ConditionRecord (s : CutLaw) (Ω : Type) [LinearOrder Ω] :=
  Σ S : MarkSupport Ω, DiagramTable s S.graph × Set Ω × (Ω → Label.{0}) × Label.{0}

theorem small_record (s : CutLaw) (Ω : Type) [LinearOrder Ω] :
    Small.{0} (ConditionRecord s Ω) := by
  unfold ConditionRecord
  infer_instance

def Joint.painted (x : Joint s Ω) (i : DiagramInk x.base.diagram) : ConditionRecord s Ω :=
  ⟨x.base.support,i.code,x.base.tags.dom,i.outer ∘ x.base.tags.val,i.outer x.val⟩

set_option maxHeartbeats 1000000 in
theorem Joint.painted_le {x y : Joint s Ω} {a₁ : DiagramInk x.base.diagram}
    {a₂ : DiagramInk y.base.diagram} (e : x.painted a₁ = y.painted a₂) : y ≤ x := by
  rcases x with ⟨@⟨S,X,cx,d,h,t,a,b⟩,v,vp⟩
  rcases y with ⟨@⟨T,Y,cy,d',h',t',a',b'⟩,w,wp⟩
  letI : CompleteBooleanAlgebra X := cx
  letI : CompleteBooleanAlgebra Y := cy
  have r : S = T := (Sigma.mk.inj e).1
  subst T
  have k := eq_of_heq (Sigma.mk.inj e).2
  change (a₁.code,t.dom,a₁.outer ∘ t.val,a₁.outer v) =
    (a₂.code,t'.dom,a₂.outer ∘ t'.val,a₂.outer w) at k
  simp only [Prod.mk.injEq] at k
  obtain ⟨i,j,l,m⟩ := k
  let p : Prep s Ω := ⟨S,X,d,h,t,a,b⟩
  let q : Prep s Ω := ⟨S,Y,d',h',t',a',b'⟩
  let f : PrepArrow p q := ⟨Subset.rfl,DiagramInk.map i h,fun r hr =>
    ⟨show r ∈ t'.dom from j ▸ (show r ∈ t.dom from hr),(DiagramInk.image i h (congrFun l r)).symm⟩⟩
  have u : q ≤ p := ⟨f⟩
  refine ⟨u,?_⟩
  change w ≤ (Prep.up u).map v
  have z : Prep.up u = f.act.out := PrepArrow.unique_top _ f
  rw [z]
  exact (DiagramInk.image i h m).symm.le

/-- The selector has a small domain even before a condition is given. -/
def recordPick {A : Type} (t : {C : Set A // C.Nonempty}) : A := t.property.choose

theorem recordPick_mem {A : Type} (t : {C : Set A // C.Nonempty}) :
    recordPick t ∈ t.val := t.property.choose_spec

abbrev RecordAlphabet (s : CutLaw) (Ω : Type) [LinearOrder Ω] :=
  Shrink.{0} (ConditionRecord s Ω)

def recordEquiv (s : CutLaw) (Ω : Type) [LinearOrder Ω] :
    ConditionRecord s Ω ≃ RecordAlphabet s Ω := equivShrink _

def Joint.palette (x : Joint s Ω) : {C : Set (RecordAlphabet s Ω) // C.Nonempty} :=
  ⟨Set.range (fun i => recordEquiv s Ω (x.painted i)),
    ⟨_, Diagram.ink x.base.good, rfl⟩⟩

def Joint.record (x : Joint s Ω) : ConditionRecord s Ω :=
  (recordEquiv s Ω).symm (recordPick x.palette)

theorem Joint.record_painted (x : Joint s Ω) :
    ∃ i, x.painted i = x.record := by
  obtain ⟨i, h⟩ := recordPick_mem x.palette
  exact ⟨i, (recordEquiv s Ω).eq_symm_apply.mpr h⟩

theorem Joint.record_le {x y : Joint s Ω} (e : x.record = y.record) : y ≤ x := by
  obtain ⟨i, a⟩ := x.record_painted
  obtain ⟨j, b⟩ := y.record_painted
  exact Joint.painted_le (a.trans (e.trans b.symm))

theorem Joint.record_cone {x y : Joint s Ω} (e : x.record = y.record) :
    cone x = cone y :=
  le_antisymm (cone_mono (Joint.record_le e.symm)) (cone_mono (Joint.record_le e))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
