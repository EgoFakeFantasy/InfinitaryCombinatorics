import Formalizations.UniversalNull.ChargePath
import Formalizations.UniversalNull.RelativeStrict

/-! The common product step of the joint reading argument, on the actual
normalized tile completion. Only old tests and the new factor are inputs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set InfinitaryCombinatorics.Forcing SamplerState
open scoped InfinitaryCombinatorics.Forcing ENNReal

namespace Relative
universe u

open Filter MeasureTheory

variable {X Ω : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (H : Set Ω) (mh : MeasurableSet H)

abbrev SectionSpace (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) :=
  events ((residual X).curry (ae ν))

variable {M A W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra W] {f : CompleteLatticeHom M A} {g : CompleteLatticeHom M W}
    (c : Columns f g)

def rectangles : Set (ProductBA f g) := {b | ∃ a t, b = c.left a ⊓ c.right t}

theorem rect_bottom : ⊥ ∈ rectangles c := ⟨⊥,⊥,by simp⟩

theorem rect_top : ⊤ ∈ rectangles c := ⟨⊤,⊤,by simp⟩

theorem rect_inter (u : ProductBA f g) (hu : u ∈ rectangles c)
    (v : ProductBA f g) (hv : v ∈ rectangles c) : u ⊓ v ∈ rectangles c := by
  obtain ⟨a,t,rfl⟩ := hu
  obtain ⟨b,s,rfl⟩ := hv
  exact ⟨a ⊓ b,t ⊓ s,by rw [inf_inf_inf_comm,InfHomClass.map_inf,InfHomClass.map_inf]⟩

theorem rect_dense (x : ProductBA f g) (h : x ≠ ⊥) :
    ∃ d ∈ rectangles c, d ≠ ⊥ ∧ d ≤ x := by
  obtain ⟨a,t,ne,le⟩ := c.dense x h
  exact ⟨_,⟨a,t,rfl⟩,ne,le⟩

variable (j : BoundedLatticeHom (ProductBA f g) (SectionSpace X ν))
    (pres : ∀ s, IsLUB (j '' s) (j (sSup s)))

include mh pres in
theorem common_path (q : X → ProductBA f g → ℝ≥0∞)
    (hq : ∀ x, Charge (q x)) (read : ∀ a, Readable (fun x => q x a))
    (old : ∀ a, ∃ E, ∃ me : MeasurableSet E, event _ E me = j (c.left a) ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
        (ν.restrict H).real univ * (q x (c.left a)).toReal)
    (truth : ∀ t, ∃ S : Set X, ∃ ms : MeasurableSet S,
      event _ (Prod.fst ⁻¹' S : Set (X × Ω)) (ms.preimage measurable_fst) = j (c.right t) ∧
        ∀ᶠ x in residual X, (x ∈ S → q x (c.right t) = 1) ∧ (x ∉ S → q x (c.right t) = 0))
    (b : ProductBA f g) (V : Set (X × Ω)) (mv : MeasurableSet V) (ev : event _ V mv = j b) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) =
      (ν.restrict H).real univ * (q x b).toReal := by
  have rect (d) (hd : d ∈ rectangles c) : ∃ E, ∃ me : MeasurableSet E,
      event _ E me = j d ∧ ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
        (ν.restrict H).real univ * (q x (d ⊓ ⊤)).toReal := by
    obtain ⟨a,t,rfl⟩ := hd
    obtain ⟨E,m,e,h⟩ := old a
    obtain ⟨S,n,r,l⟩ := truth t
    refine ⟨_,m.inter (n.preimage measurable_fst),?_,?_⟩
    · rw [InfHomClass.map_inf,← e,← r]; rfl
    filter_upwards [h,l] with x hx k
    rw [inf_top_eq]
    by_cases yes : x ∈ S
    · have eq : fibre (E ∩ Prod.fst ⁻¹' S) x = fibre E x := by
        ext y
        simp [fibre,yes]
      rw [eq,(hq x).full_cut (k.1 yes),hx]
    have eq : fibre (E ∩ Prod.fst ⁻¹' S) x = ∅ := by
      ext y
      simp [fibre,yes]
    have z : q x (c.left a ⊓ c.right t) = 0 :=
      bot_unique (((hq x).mono inf_le_right).trans_eq (k.2 yes))
    simp [eq,z]
  simpa only [inf_top_eq] using scaled_charge_path ν H mh j pres (rectangles c) (rect_bottom c)
    (rect_top c) (rect_inter c) (rect_dense c) q hq read ⊤ ((ν.restrict H).real univ)
    measureReal_nonneg (Eventually.of_forall fun x => by simp [(hq x).2.1]) rect b V mv ev


open Classical in
theorem extend_common_path (p : X → A → ℝ≥0∞) (hp : ∀ x, Charge (p x))
    (read : ∀ a, Readable (fun x => p x a))
    (v : X → Point W) (rv : ∀ t, ∃ S : Set X, MeasurableSet S ∧
      ∀ᶠ x in residual X, v x t ↔ x ∈ S)
    (same : ∀ m, ∀ᶠ x in residual X, v x (g m) → p x (f m) = 1) :
    ∃ q : X → ProductBA f g → ℝ≥0∞, (∀ x, Charge (q x)) ∧
      (∀ d, Readable (fun x => q x d)) ∧
      (∀ a, ∀ᶠ x in residual X, q x (c.left a) = p x a) ∧
      (∀ a t, ∀ᶠ x in residual X, q x (c.left a ⊓ c.right t) =
        if v x t then p x a else 0) ∧
      ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (H : Set Ω), MeasurableSet H →
      ∀ j : BoundedLatticeHom (ProductBA f g) (SectionSpace X ν),
        (∀ s, IsLUB (j '' s) (j (sSup s))) →
        (∀ a, ∃ E, ∃ me : MeasurableSet E, event _ E me = j (c.left a) ∧
          ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) =
            (ν.restrict H).real univ * (p x a).toReal) →
        (∀ t, ∃ S : Set X, ∃ ms : MeasurableSet S,
          event _ (Prod.fst ⁻¹' S : Set (X × Ω)) (ms.preimage measurable_fst) = j (c.right t) ∧
            ∀ᶠ x in residual X, v x t ↔ x ∈ S) →
        ∀ b V (mv : MeasurableSet V), event _ V mv = j b →
          ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) =
            (ν.restrict H).real univ * (q x b).toReal := by
  have kill (a t) (h : c.left a ⊓ c.right t = ⊥) : a ⊓ f (project g t) = ⊥ := by
    rw [inf_comm,← project_inf_eq_bot c.right,left_correct f g c.left c.right c.projL c.projR] at h
    exact (foot_zero f g a t).mp h
  obtain ⟨q,hq,rq,old,cut⟩ := aligned_product p hp read c.left.toBoundedLatticeHom
    c.right.toBoundedLatticeHom v rv f.toBoundedLatticeHom g.toBoundedLatticeHom
    (project g) (proj_gc g) kill same
  refine ⟨q,hq,rq,old,cut,?_⟩
  intro μ _ K mK l hl left right
  apply common_path μ K mK c l hl q hq rq
  · intro a
    obtain ⟨E,m,e,h⟩ := left a
    refine ⟨E,m,e,?_⟩
    filter_upwards [h,old a] with x hx ex
    change q x (c.left a) = _ at ex
    rw [ex,hx]
  intro t
  obtain ⟨S,m,e,h⟩ := right t
  refine ⟨S,m,e,?_⟩
  filter_upwards [h,cut ⊤ t] with x hx ex
  change q x (c.left ⊤ ⊓ c.right t) = _ at ex
  simp [(hp x).2.1,hx] at ex
  exact ⟨fun u => by simpa [u] using ex,fun u => by simpa [u] using ex⟩

end Relative

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
