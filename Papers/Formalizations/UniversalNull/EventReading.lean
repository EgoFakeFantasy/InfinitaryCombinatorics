import Formalizations.UniversalNull.BaireReading
import Formalizations.UniversalNull.StoneLabels

/-! Realize names on the Stone space by a single system of ultrafilters.
The extension kills every small set of the original filter, including
nonmeasurable ones. Each finite equation can hold on its own large set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState
open scoped ENNReal Topology
universe u

variable {X M : Type*} [MeasurableSpace X] [CompleteBooleanAlgebra M] {L : Filter X}

theorem event_extension (ρ : BoundedLatticeHom (events L) M) :
    ∃ f : BoundedLatticeHom (Set X) M,
      (∀ s ms, f s = ρ (event _ s ms)) ∧ ∀ s ∈ L, f s = ⊤ := by
  let D := {d : Set X × Set X // MeasurableSet d.1 ∧ ∀ᶠ x in L, x ∈ d.1 → x ∈ d.2}
  let a (i : D) := i.val.2
  let b (i : D) := ρ (event L i.val.1 i.property.1)
  obtain ⟨f,h⟩ := extend_demands a b
    ⟨⟨(univ,univ),MeasurableSet.univ,Eventually.of_forall fun _ => id⟩,TopHomClass.map_top ρ⟩ (by
      intro i e
      have eq : event L i.val.1 i.property.1 = ⊥ := by
        apply bot_unique
        apply (event_le L (ht := MeasurableSet.empty)).mpr
        exact i.property.2.mono fun _ h hx => (show a i = ∅ from e) ▸ h hx
      dsimp [b]
      rw [eq,BotHomClass.map_bot]) (by
      intro i j
      refine ⟨⟨(i.val.1 ∩ j.val.1,i.val.2 ∩ j.val.2),i.property.1.inter j.property.1,?_⟩,
        le_rfl,?_⟩
      · exact (i.property.2.and j.property.2).mono fun _ h hx => ⟨h.1 hx.1,h.2 hx.2⟩
      exact (InfHomClass.map_inf ρ (event _ _ i.property.1) (event _ _ j.property.1)).ge)
  refine ⟨f,fun s ms => le_antisymm ?_
    (h ⟨(s,s),ms,Eventually.of_forall fun _ => id⟩),fun s hs => ?_⟩
  · apply compl_le_compl_iff_le.mp
    rw [← map_compl' f,← map_compl' ρ]
    exact h ⟨(sᶜ,sᶜ),ms.compl,Eventually.of_forall fun _ => id⟩
  apply top_unique
  rw [← TopHomClass.map_top ρ]
  exact h ⟨(univ,s),MeasurableSet.univ,
    (show ∀ᶠ x in L, x ∈ s from hs).mono fun _ k _ => k⟩

structure Reading (ρ : BoundedLatticeHom (events L) M) where
  filters : Point M → Ultrafilter X
  fine : ∀ x, (filters x : Filter X) ≤ L
  test : ∀ x : Point M, ∀ s (ms : MeasurableSet s), s ∈ filters x ↔ x (ρ (event _ s ms))
  op : ∀ s, IsOpen {x | s ∈ filters x}

theorem reading_exists (ρ : BoundedLatticeHom (events L) M) : Nonempty (Reading ρ) := by
  obtain ⟨f,eq,full⟩ := event_extension ρ
  let U (x : Point M) := pointFilter (x.comp f)
  refine ⟨⟨U,fun x s hs => ?_,fun x s ms => ?_,fun s => trace_open (f s)⟩⟩
  · change x (f s)
    rw [full s hs,TopHomClass.map_top]
    trivial
  change x (f s) ↔ _
  rw [eq s ms]

namespace Reading
variable {ρ : BoundedLatticeHom (events L) M} (U : Reading ρ)

def value (f : X → ℝ≥0∞) (x : Point M) := ((U.filters x).map f).lim

theorem cv (f : X → ℝ≥0∞) (x : Point M) :
    Tendsto f (U.filters x : Filter X) (𝓝 (U.value f x)) := Ultrafilter.le_nhds_lim _

theorem continuous (f : X → ℝ≥0∞) : Continuous (U.value f) := by
  rw [continuous_iff_continuousAt]
  intro x s hs
  change U.value f ⁻¹' s ∈ 𝓝 x
  obtain ⟨t,ht,ct,sub⟩ := exists_mem_nhds_isClosed_subset hs
  have hx : f ⁻¹' t ∈ U.filters x := U.cv f x ht
  exact mem_of_superset ((U.op (f ⁻¹' t)).mem_nhds hx) fun y hy =>
    sub (ct.mem_of_tendsto (U.cv f y) hy)

theorem mono {f g : X → ℝ≥0∞} (h : f ≤ᶠ[L] g) (x : Point M) :
    U.value f x ≤ U.value g x :=
  le_of_tendsto_of_tendsto (U.cv _ x) (U.cv _ x) (h.filter_mono (U.fine x))

theorem charge {A : Type*} [BooleanAlgebra A] (p : X → A → ℝ≥0∞)
    (zero : ∀ᶠ y in L, p y ⊥ = 0) (one : ∀ᶠ y in L, p y ⊤ = 1)
    (add : ∀ a b, a ⊓ b = ⊥ → ∀ᶠ y in L, p y (a ⊔ b) = p y a + p y b)
    (x : Point M) : Charge (fun a => U.value (fun y => p y a) x) := by
  have c := fun a => U.cv (fun y => p y a) x
  refine ⟨tendsto_nhds_unique (c _) (tendsto_const_nhds.congr'
    (zero.filter_mono (U.fine x) |>.mono fun _ h => h.symm)),
    tendsto_nhds_unique (c _) (tendsto_const_nhds.congr'
    (one.filter_mono (U.fine x) |>.mono fun _ h => h.symm)),?_⟩
  exact fun a b d => tendsto_nhds_unique (c _)
    (((c a).add (c b)).congr' (((add a b d).filter_mono (U.fine x)).mono fun _ h => h.symm))

end Reading

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
