import Formalizations.UniversalNull.NameLimit
import Formalizations.UniversalNull.ChargePath

/-! A path identity through a directed limit. The density hypothesis is
on the source. It is not imposed on the full random extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {X Ω : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (H : Set Ω) (mh : MeasurableSet H)
    {ι A : Type*} [CompleteBooleanAlgebra A] [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {C : ι → Type*} [∀ i, CompleteBooleanAlgebra (C i)]
    (f : ∀ i, BoundedLatticeHom (C i) A)
    (j : BoundedLatticeHom A (events ((residual X).curry (ae ν))))
    (pres : ∀ s, IsLUB (j '' s) (j (sSup s)))

include mh pres in
theorem limit_path_of_name
    (dense : ∀ a : A, a ≠ ⊥ → ∃ i b, f i b ≠ ⊥ ∧ f i b ≤ a)
    (p : ∀ i, X → C i → ℝ≥0∞)
    (agree : ∀ i k, i ≤ k → ∀ a, ∃ b, f k b = f i a ∧
      ∀ᶠ x in residual X, p k x b = p i x a)
    (q : X → A → ℝ≥0∞) (hq : ∀ x, Charge (q x)) (rq : ∀ a, Readable (fun x => q x a))
    (eq : ∀ i a, ∀ᶠ x in residual X, q x (f i a) = p i x a)
    (old : ∀ i a, ∃ E, ∃ me : MeasurableSet E, event _ E me = j (f i a) ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
        (ν.restrict H).real univ * (p i x a).toReal) :
    ∀ a V (mv : MeasurableSet V), event _ V mv = j a →
        ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) =
          (ν.restrict H).real univ * (q x a).toReal := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let D := {d | ∃ i, d ∈ range (f i)}
  have zero : ⊥ ∈ D := ⟨i₀,⊥,by simp⟩
  have one : ⊤ ∈ D := ⟨i₀,⊤,by simp⟩
  have inter : ∀ a ∈ D, ∀ b ∈ D, a ⊓ b ∈ D := by
    rintro _ ⟨i,a,rfl⟩ _ ⟨k,b,rfl⟩
    obtain ⟨l,il,kl⟩ := exists_ge_ge i k
    obtain ⟨a',ha,_⟩ := agree i l il a
    obtain ⟨b',hb,_⟩ := agree k l kl b
    exact ⟨l,a' ⊓ b',by rw [InfHomClass.map_inf,ha,hb]⟩
  have den (a) (na : a ≠ ⊥) : ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ a := by
    obtain ⟨i,b,nb,l⟩ := dense a na
    exact ⟨_,⟨i,b,rfl⟩,nb,l⟩
  have test (d) (hd : d ∈ D) : ∃ E, ∃ me : MeasurableSet E, event _ E me = j d ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
        (ν.restrict H).real univ * (q x (d ⊓ ⊤)).toReal := by
    obtain ⟨i,a,rfl⟩ := hd
    obtain ⟨E,m,e,h⟩ := old i a
    refine ⟨E,m,e,?_⟩
    filter_upwards [h,eq i a] with x hx ex
    rw [inf_top_eq,ex,hx]
  intro a V mv ev
  simpa only [inf_top_eq] using scaled_charge_path ν H mh j pres D zero one inter den
    q hq rq ⊤ ((ν.restrict H).real univ) measureReal_nonneg
    (Eventually.of_forall fun x => by simp [(hq x).2.1]) test a V mv ev

include mh pres in
theorem limit_path (hf : ∀ i, Function.Injective (f i))
    (dense : ∀ a : A, a ≠ ⊥ → ∃ i b, f i b ≠ ⊥ ∧ f i b ≤ a)
    (p : ∀ i, X → C i → ℝ≥0∞) (hp : ∀ i x, Charge (p i x))
    (read : ∀ i a, Readable (fun x => p i x a))
    (agree : ∀ i k, i ≤ k → ∀ a, ∃ b, f k b = f i a ∧
      ∀ᶠ x in residual X, p k x b = p i x a)
    (old : ∀ i a, ∃ E, ∃ me : MeasurableSet E, event _ E me = j (f i a) ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
        (ν.restrict H).real univ * (p i x a).toReal) :
    ∃ q : X → A → ℝ≥0∞, (∀ x, Charge (q x)) ∧ (∀ a, Readable (fun x => q x a)) ∧
      (∀ i a, ∀ᶠ x in residual X, q x (f i a) = p i x a) ∧
      ∀ a V (mv : MeasurableSet V), event _ V mv = j a →
        ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) =
          (ν.restrict H).real univ * (q x a).toReal := by
  obtain ⟨q,hq,rq,eq⟩ := readable_limit f hf p hp read agree
  exact ⟨q,hq,rq,eq,limit_path_of_name ν H mh f j pres dense p agree q hq rq eq old⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
