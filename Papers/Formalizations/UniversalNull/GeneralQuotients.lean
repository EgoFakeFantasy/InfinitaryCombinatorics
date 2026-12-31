import Formalizations.UniversalNull.FamilyOrbit
import Formalizations.UniversalNull.SlotHit
import Formalizations.UniversalNull.RelativeStrict

/-! Both strict quotients at an arbitrary sampler stage. Only the
single-position instances of the identities are needed here. The
unrestricted finite-table states are fixed before testing any event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {G : Type*} [Group G]

structure FixedAction (G : Type*) [Group G] {U A : Type u}
    [CompleteBooleanAlgebra U] [CompleteBooleanAlgebra A]
    (f : CompleteLatticeHom U A) where
  act : G → A ≃o A
  unit : ∀ a, act 1 a = a
  mul : ∀ g h a, act g (act h a) = act (g*h) a
  fixed : ∀ a, a ∈ range f ↔ ∀ g, act g a = a


variable {U A B : Type u} [CompleteBooleanAlgebra U] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B] (f : CompleteLatticeHom U A) (j : CompleteLatticeHom U B)

variable [Countable G]
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {W : Table → Type u} [∀ D, CompleteBooleanAlgebra (W D)]
    {ρ : ∀ D, Point (W D) → Y → ℝ≥0∞} {R : ∀ D, Y → W D}
    (J : ∀ D, NameIntegral (ρ D)) (g : ∀ D, StrictName (R D) (ρ D))
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable (P : Law (law b a) Y) (e : B ≃o Rand (law b a) Y)
    (k : ∀ D : Table, Fin D.n → CompleteLatticeHom A (W D))
    (quot : ∀ D i, ∃ p, StrictName (project (k D i)) p)
    (pin : ∀ D i t, ∀ᶠ x in residual (Point (W D)),
      x (k D i (f t)) → slotName P (J D) (cyl (D.c i)) x (e (j t)) = 1)
    (possible : ForwardPossible (law b a) (fun D d => R D d ≠ ⊥))

include hb ha g quot pin possible in

theorem forward_orbit (α : FixedAction G f) :
    ∃ q, StrictName (Relative.foot j f) q := by
  have pd (D : Table) (i) : law b a (cyl (D.c i)) ≠ 0 := fun h =>
    (mass_pos b a hb ha _).ne' ((measureReal_eq_zero_iff).mpr h)
  choose s hs using fun D i => slot_strict P (J D) (cyl_measurable _) (pd D i)
  let r (D : Table) (i : Fin D.n) (v : B) := s D i (e v)
  have h (D : Table) (i : Fin D.n) : StrictName (r D i)
      (fun x v => slotName P (J D) (cyl (D.c i)) x (e v)) :=
    ⟨fun x => ((hs D i).charge x).pull (BoundedLatticeHom.ofClass e),
      fun v => (hs D i).read _,fun v => (hs D i).support _⟩
  choose q hq using quot
  choose z hz using fun D i => (hq D i).average (h D i)
  let u (l : Σ D : Table, Fin D.n) (v : B) := project (k l.1 l.2) (r l.1 l.2 v)
  refine family_orbit f j α.act (orbit_projection f α.act α.unit α.mul α.fixed)
    u (fun l => z l.1 l.2) (fun l => hz l.1 l.2) ?_ ?_
  · rintro ⟨D,i⟩ v
    exact (project_le (k D i)).mpr
      (StrictName.upper ((k D i).comp f) j (h D i) (pin D i) v)
  intro v nv
  have ne : e v ≠ ⊥ := fun eq => nv (e.injective (eq.trans (map_bot e).symm))
  obtain ⟨D,i,hi⟩ := hit_table J g b a hb ha P possible s hs _ ne
  refine ⟨⟨D,i⟩,fun eq => hi (bot_unique ?_)⟩
  have le := (project_le (k D i)).mp (show project (k D i) (r D i v) ≤ ⊥ from eq.le)
  exact le.trans_eq (map_bot _)

include hb ha g quot pin possible in
theorem both_directions (fi : Function.Injective f) (ji : Function.Injective j)
    (α : FixedAction G f) (β : FixedAction G j)
    {s : A → B} {τ : Point B → A → ℝ≥0∞} (hτ : StrictName s τ)
    (base : ∀ t, ∀ᶠ x in residual (Point B), x (j t) → τ x (f t) = 1)
    (hit : ∀ v, v ≠ ⊥ → ∃ l, s (α.act l v) ≠ ⊥) :
    ∃ c : Relative.Columns f j, (∀ t, c.left (f t) = c.right (j t)) ∧
      (∃ p, StrictName (project c.left) p) ∧ (∃ p, StrictName (project c.right) p) := by
  obtain ⟨c⟩ := Relative.columns f j fi ji
  obtain ⟨v,hv⟩ := forward_orbit f j J g b a hb ha P e k quot pin possible α
  obtain ⟨w,hw⟩ := reverse_orbit j f β.act (orbit_projection j β.act β.unit β.mul β.fixed)
    α.act (fun l t => (α.fixed _).mp (mem_range_self t) l) hτ base hit
  obtain ⟨p,hp,_,_⟩ := c.pushLeft fi hv
  obtain ⟨q,hq,_,_⟩ := c.pushRight hw
  exact ⟨c,c.comm fi,⟨p,hp⟩,⟨q,hq⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
