import Formalizations.UniversalNull.ForestEvents
import Formalizations.UniversalNull.ChargeIntegral

/-! Simultaneous ultrafilter regularization, with a separate residual set per test. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]

theorem residual_lub (s : Set (events (residual X))) : ∃ p, IsLUB s p := by
  choose E me eq using fun i : s => event_rep _ i.val
  obtain ⟨U,mU,up,least⟩ := open_join E me
  refine ⟨event _ U mU.measurableSet,?_,?_⟩
  · intro p hp
    rw [← (show event _ _ _ = p from eq ⟨p,hp⟩)]
    exact up ⟨p,hp⟩
  intro p hp
  obtain ⟨W,mw,rfl⟩ := event_rep _ p
  apply least W mw
  intro i
  exact (show event _ (E i) (me i) ≤ event (residual X) W mw by
    rw [eq i]
    exact hp i.property)

@[reducible] def residualBA : CompleteBooleanAlgebra (events (residual X)) := by
  letI : SupSet (events (residual X)) := ⟨fun s => (residual_lub s).choose⟩
  exact { eventBA (residual X), completeLatticeOfSup (events (residual X)) (fun s =>
    (residual_lub s).choose_spec) with }

theorem lift_borel :
    ∃ f : BoundedLatticeHom (Set X) (events (residual X)),
      ∀ s hs, f s = event _ s hs := by
  let := residualBA (X := X)
  obtain ⟨f,hf⟩ := extend_demands (fun i : {s : Set X // MeasurableSet s} => i.val)
    (fun i => event (residual X) i.val i.property) ⟨⟨_,MeasurableSet.univ⟩,rfl⟩
    (by rintro ⟨s,h⟩ (e : s = ∅); subst s; rfl)
    (fun i j => ⟨⟨_,i.property.inter j.property⟩,le_rfl,le_rfl⟩)
  refine ⟨f,fun s hs => le_antisymm ?_ (hf ⟨s,hs⟩)⟩
  apply compl_le_compl_iff_le.mp
  rw [← map_compl' f]
  exact hf ⟨_,hs.compl⟩

theorem neighbourhood_point (x : X) :
    ∃ p : Point (events (residual X)), ∀ s (h : IsOpen s), x ∈ s →
      p (event _ s h.measurableSet) := by
  obtain ⟨p,hp⟩ := extend_demands
    (fun i : {s : Set X // IsOpen s ∧ x ∈ s} =>
      event (residual X) i.val i.property.1.measurableSet)
    (fun _ => (⊤ : Prop)) ⟨⟨univ,isOpen_univ,trivial⟩,rfl⟩ (by
      intro i e
      have off : ∀ᶠ y in residual X, y ∈ i.val → False :=
        (event_le _ (ht := MeasurableSet.empty)).mp e.le
      obtain ⟨_,hy,no⟩ := (dense_of_mem_residual off).inter_open_nonempty _
        i.property.1 ⟨x,i.property.2⟩
      exact (no hy).elim)
    (fun i j => ⟨⟨_,i.property.1.inter j.property.1,i.property.2,j.property.2⟩,le_rfl,le_top⟩)
  exact ⟨p,fun s h hx => hp ⟨s,h,hx⟩ trivial⟩

def pointFilter (p : Point (Set X)) : Ultrafilter X :=
  Ultrafilter.ofComplNotMemIff {
    sets := {s | p s}
    univ_sets := show p ⊤ from Eq.mpr (show p ⊤ = True from p.map_top') trivial
    sets_of_superset := fun {s t} h le =>
      (show p s ≤ p t from inf_eq_left.mp (by rw [← InfHomClass.map_inf p,inf_eq_left.mpr le])) h
    inter_sets := fun {s t} h k => show p (s ⊓ t) from by rw [InfHomClass.map_inf p]; exact ⟨h,k⟩
  } (by intro s; change ¬ p sᶜ ↔ p s; rw [map_compl']; exact not_not)

theorem fine_filters (X : Type*) [TopologicalSpace X] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ U : X → Ultrafilter X, (∀ x, (U x : Filter X) ≤ residual X) ∧
      (∀ s : Set X, ∃ t, MeasurableSet t ∧ ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ t) ∧
      (∀ s : Set X, MeasurableSet s → ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ s) := by
  obtain ⟨f,hf⟩ := lift_borel (X := X)
  choose p hp using fun x : X => neighbourhood_point x
  have readback (s : Set X) (hs : MeasurableSet s) :
      ∀ᶠ x in residual X, p x (event _ s hs) ↔ x ∈ s := by
    obtain ⟨u,hu,eq⟩ := hs.residualEq_isOpen
    have e : event (residual X) s hs = event _ u hu.measurableSet :=
      le_antisymm (eq.mono fun _ h => h.mp) (eq.mono fun _ h => h.mpr)
    rw [e]
    filter_upwards [eq,closure_residualEq hu.isLocallyClosed] with x ex ax
    refine ⟨fun hx => ex.mpr (ax.mp ?_),fun hx => hp x u hu (ex.mp hx)⟩
    by_contra no
    have hy := hp x _ isClosed_closure.isOpen_compl (show x ∈ (closure u)ᶜ from no)
    have d : event (residual X) u hu.measurableSet ⊓
        event _ (closure u)ᶜ isClosed_closure.isOpen_compl.measurableSet = ⊥ :=
      bot_unique (Eventually.of_forall fun _ h => (h.2 (subset_closure h.1)).elim)
    have bad := (show p x (_ ⊓ _) from (p x).map_inf' _ _ ▸
      (show p x (event _ u hu.measurableSet) ⊓ p x (event _ (closure u)ᶜ
        isClosed_closure.isOpen_compl.measurableSet) from ⟨hx,hy⟩))
    simp [d] at bad
  refine ⟨fun x => pointFilter ((p x).comp f),?_,fun s => ?_,fun s hs => ?_⟩
  · intro x s hs
    obtain ⟨t,sub,gt,dt⟩ := mem_residual.mp hs
    have e : event (residual X) t gt.measurableSet = ⊤ :=
      top_unique ((event_le _ (hs := MeasurableSet.univ)).mpr
        ((show ∀ᶠ y in residual X, y ∈ t from residual_of_dense_Gδ gt dt).mono fun _ h _ => h))
    apply mem_of_superset _ sub
    change p x (f t)
    rw [hf t gt.measurableSet,e]
    simp
  · obtain ⟨t,ht,e⟩ := event_rep _ (f s)
    refine ⟨t,ht,?_⟩
    change ∀ᶠ x in residual X, p x (f s) ↔ x ∈ t
    rw [← e]
    exact readback t ht
  change ∀ᶠ x in residual X, p x (f s) ↔ x ∈ s
  rw [hf s hs]
  exact readback s hs

theorem regularizing_filters (X : Type*) [TopologicalSpace X] [BaireSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ U : X → Ultrafilter X,
      (∀ s : Set X, ∃ t, MeasurableSet t ∧ ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ t) ∧
      (∀ s : Set X, MeasurableSet s → ∀ᶠ x in residual X, s ∈ U x ↔ x ∈ s) := by
  obtain ⟨U,_,h⟩ := fine_filters X
  exact ⟨U,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
