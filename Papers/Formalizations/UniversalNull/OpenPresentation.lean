import Formalizations.UniversalNull.ConeCompression
import Formalizations.UniversalNull.BaireReading
import Formalizations.UniversalNull.RandomEvents

/-! The forcing completion of the open forest, as the algebra of all
Borel events modulo meagreness. The isomorphism intertwines the action. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Birth
variable {Z : Type u} [TopologicalSpace Z]

abbrev ForestBA (Z : Type u) [TopologicalSpace Z] := Completion (OpenPos Z)
def opens (p : OpenPos Z) := old (⟨p.val,p.property.1⟩ : OpenPart Z)

theorem open_onto (x : events (residual (World Z))) (ne : x ≠ ⊥) :
    ∃ p, opens p = x := by
  obtain ⟨s,m,rfl⟩ := event_rep _ x
  obtain ⟨V,h,e⟩ := m.residualEq_isOpen
  have eq : event (residual (World Z)) s m = event _ V h.measurableSet :=
    Subtype.ext (Germ.coe_eq.mpr (e.mono fun _ h => propext h))
  have n : V.Nonempty := by
    by_contra nv
    have H := not_nonempty_iff_eq_empty.mp nv
    subst V
    exact ne eq
  exact ⟨⟨V,h,n⟩,eq.symm⟩

variable [CompactSpace Z]

theorem opens_nonzero (p : OpenPos Z) : opens p ≠ ⊥ := by
  intro eq
  have h : ∀ᶠ x in residual (World Z), x ∈ p.val → x ∈ (∅ : Set (World Z)) :=
    (event_le _ (hs := p.property.1.measurableSet) (ht := MeasurableSet.empty)).mp eq.le
  obtain ⟨x,hx,n⟩ := (dense_of_mem_residual h).inter_open_nonempty _ p.property.1 p.property.2
  exact n hx

theorem open_compat (p q : OpenPos Z) :
    Disjoint (opens p) (opens q) ↔ Disjoint (cone p) (cone q) := by
  rw [disjoint_iff,disjoint_iff,← not_iff_not]
  change opens p ⊓ opens q ≠ ⊥ ↔ cone p ⊓ cone q ≠ ⊥
  rw [cone_compat]
  constructor
  · intro ne
    have h : (p.val ∩ q.val).Nonempty := by
      by_contra no
      apply ne
      change event (residual (World Z)) (p.val ∩ q.val)
        (p.property.1.measurableSet.inter q.property.1.measurableSet) = ⊥
      have e := not_nonempty_iff_eq_empty.mp no
      exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp [e]))
    exact ⟨⟨_,p.property.1.inter q.property.1,h⟩,inter_subset_left,inter_subset_right⟩
  rintro ⟨r,hp,hq⟩
  obtain ⟨x,hx⟩ := r.property.2
  exact opens_nonzero (Z := Z) ⟨_,p.property.1.inter q.property.1,⟨x,hp hx,hq hx⟩⟩

theorem forest_presentation (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z] :
    ∃ e : ForestBA Z ≃o events (residual (World Z)), ∀ p, e (cone p) = opens p := by
  let := residualBA (X := World Z)
  have d : ∀ x : events (residual (World Z)), spanned opens x := by
    apply span_of_dense
    intro x n
    obtain ⟨p,rfl⟩ := open_onto x n
    exact ⟨p,n,le_rfl⟩
  obtain ⟨j,h,_,r⟩ := fixed_compare cone opens (fun _ : Unit => OrderIso.refl _)
    cone_span (fun _ _ => rfl) (fun _ _ => d _) (open_compat (Z := Z))
  have onto : Function.Surjective j := fun x => (r x).mpr fun _ => rfl
  exact ⟨OrderIso.ofSurjective j onto,h⟩

omit [CompactSpace Z] in
theorem forest_action (e : ForestBA Z ≃o events (residual (World Z)))
    (rep : ∀ p, e (cone p) = opens p) (α : Dynamics (ForestBA Z))
    (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p)) (g : Move) (x : ForestBA Z) :
    e (α.map g x) = RandomColumn.pull (fun w => g⁻¹ • w) (continuous_move g⁻¹).measurable
      (tendsto_residual_of_isOpenMap (continuous_move g⁻¹) (open_move g⁻¹)) (e x) := by
  by_cases h : e x = ⊥
  · have eq := e.injective (h.trans (map_bot e).symm)
    simp only [eq,BotHomClass.map_bot]
  obtain ⟨p,r⟩ := open_onto _ h
  rw [← e.injective ((rep p).trans r),act,rep,rep]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
