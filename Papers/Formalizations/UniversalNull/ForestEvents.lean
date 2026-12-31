import Formalizations.UniversalNull.ForestSuprema
import Mathlib.Order.Sublattice
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Formalizations.UniversalNull.ForestZones

/-! Measurable events modulo a filter, and the Boolean completion for forest sections. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set KeyFiltration DiagonalDensity

variable {S : Type*} [MeasurableSpace S] (L : Filter S)

def events : Sublattice (Germ L Prop) where
  carrier := {g | ∃ s : Set S, MeasurableSet s ∧ (↑(fun x => x ∈ s) : Germ L Prop) = g}
  supClosed' := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact ⟨s ∪ t,hs.union ht,rfl⟩
  infClosed' := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact ⟨s ∩ t,hs.inter ht,rfl⟩

def event (s : Set S) (hs : MeasurableSet s) : events L :=
  ⟨↑(fun x => x ∈ s),s,hs,rfl⟩

theorem event_rep (p : events L) : ∃ s, ∃ hs, event L s hs = p := by
  obtain ⟨s,hs,e⟩ := p.property
  exact ⟨s,hs,Subtype.ext e⟩

theorem event_le {s t : Set S} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    event L s hs ≤ event L t ht ↔ ∀ᶠ x in L, x ∈ s → x ∈ t := Iff.rfl

instance eventBA : BooleanAlgebra (events L) where
  __ := (inferInstance : DistribLattice (events L))
  top := event L univ MeasurableSet.univ
  bot := event L ∅ MeasurableSet.empty
  compl p := ⟨Germ.map Not p.val, by
    obtain ⟨s,hs,rfl⟩ := event_rep L p
    exact ⟨sᶜ,hs.compl,rfl⟩⟩
  inf_compl_le_bot p := by
    obtain ⟨s,hs,rfl⟩ := event_rep L p
    exact (event_le L (hs := hs.inter hs.compl) (ht := MeasurableSet.empty)).mpr
      (Eventually.of_forall fun _ h => (h.2 h.1).elim)
  top_le_sup_compl p := by
    obtain ⟨s,hs,rfl⟩ := event_rep L p
    exact (event_le L (hs := MeasurableSet.univ) (ht := hs.union hs.compl)).mpr
      (Eventually.of_forall fun x _ => Classical.em (x ∈ s))
  le_top p := by
    obtain ⟨s,hs,rfl⟩ := event_rep L p
    exact (event_le L (hs := hs) (ht := MeasurableSet.univ)).mpr
      (Eventually.of_forall fun _ _ => trivial)
  bot_le p := by
    obtain ⟨s,hs,rfl⟩ := event_rep L p
    exact (event_le L (hs := MeasurableSet.empty) (ht := hs)).mpr
      (Eventually.of_forall fun _ h => False.elim h)

variable {Z ι : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z] [Fintype ι]
    (μ : Measure (ι → Input)) [IsProbabilityMeasure μ]

theorem section_lub (pos : ∀ c, 0 < μ.real (rectangle c))
    (s : Set (events (orderFilter Z μ))) : ∃ p, IsLUB s p := by
  choose E me eq using fun i : s => event_rep _ i.val
  obtain ⟨U,mU,up,least⟩ := section_sup μ pos E me
  refine ⟨event _ U mU,?_,?_⟩
  · intro p hp
    rw [← (show event _ _ _ = p from eq ⟨p,hp⟩)]
    exact eventually_curry_iff.mpr (up ⟨p,hp⟩)
  intro p hp
  obtain ⟨W,mw,rfl⟩ := event_rep _ p
  apply eventually_curry_iff.mpr
  apply least W mw
  intro i
  exact eventually_curry_iff.mp (show event _ (E i) (me i) ≤ event _ W mw by
    rw [eq i]
    exact hp i.property)

@[reducible] def sectionBA (pos : ∀ c, 0 < μ.real (rectangle c)) :
    CompleteBooleanAlgebra (events (orderFilter Z μ)) := by
  letI : SupSet (events (orderFilter Z μ)) := ⟨fun s => (section_lub μ pos s).choose⟩
  exact { eventBA (orderFilter Z μ), completeLatticeOfSup (events (orderFilter Z μ)) (fun s =>
    (section_lub μ pos s).choose_spec) with }

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
