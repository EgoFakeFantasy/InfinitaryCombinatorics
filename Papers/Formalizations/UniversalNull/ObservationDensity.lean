import Formalizations.UniversalNull.ColourProjection
import Formalizations.UniversalNull.FixedLimitColumn

/-! Every basic relative forest condition is an event at a finite
observation level. Apply the full fixed-input limit theorem at this union. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)


theorem colour_decides {s : Finset T} {x y : Point T} (h : colour s x = colour s y)
    {t : T} (k : t ∈ s) : x t ↔ y t := by
  change x (⟨t,k⟩ : ↥s).val ↔ y (⟨t,k⟩ : ↥s).val
  rw [← colour_iff,← colour_iff,h]

theorem row_tests (q : Box (Point T)) :
    ∃ s : Finset T, ∀ y, ∃ t ∈ s, traceSet t = q.row y := by
  letI : Finite (range q.row) := (rows_finite q).to_subtype
  have test (u : range q.row) : ∃ t, traceSet t = u.val := by
    obtain ⟨_,y,rfl⟩ := u
    obtain ⟨t,e⟩ := (stoneIso T).surjective ⟨_,q.cl y⟩
    exact ⟨t,congrArg Subtype.val e⟩
  choose t e using test
  exact ⟨(finite_range t).toFinset,fun y =>
    ⟨_,(finite_range t).mem_toFinset.mpr (mem_range_self (⟨_,mem_range_self y⟩ : range q.row)),
      e _⟩⟩

theorem patch_tests (r : R) (q : Box (Point T)) :
    ∃ s : Finset T, ∀ x z : Grove f, observe f s x = observe f s z →
      x ∈ Grove.patch r q → z ∈ Grove.patch r q := by
  classical
  obtain ⟨u,h⟩ := row_tests q
  let s := insert (f r) u
  refine ⟨s,?_⟩
  rintro x z e ⟨a,k⟩
  have eq (y) : colour s (x.tree.val y) = colour s (z.tree.val y) :=
    congrArg (fun p => obsColour f s p y) e
  constructor
  · let y : Input := (0,fun _ => false)
    rw [← z.agree y]
    rw [← x.agree y] at a
    exact (colour_decides (eq y) (Finset.mem_insert_self _ _)).mp a
  intro y
  have b := k y
  obtain ⟨t,m,l⟩ := h y
  rw [← l] at b ⊢
  exact (colour_decides (eq y) (Finset.mem_insert_of_mem m)).mp b

theorem observation_union :
    DenseUnion (earlyMap f) (fun s => (Atlas.motion (paletteSet f s)).act)
      (Grove.motion f).act := by
  refine ⟨early_inj f,early_action f,fun _ _ => early_nested f,?_⟩
  intro p n
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense p n
  obtain ⟨r,q,a,k⟩ := h x hx
  obtain ⟨s,tests⟩ := patch_tests f r q
  have op := observe_open f s _ (Grove.patch_open r q)
  refine ⟨s,region op,(region_ne op).mpr ⟨_,mem_image_of_mem _ a⟩,
    region_mono (op.preimage (observe_cont f s)) h ?_⟩
  rintro z ⟨w,hw,e⟩
  exact k (tests w z e hw)


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {I : Type} [Fintype I]
include hb ha in
theorem old_observation (v : Extension (inputs b a I) (GroveBA f)) (nv : v ≠ ⊥)
    (fix : ∀ g, ((Grove.motion f).act.append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ s, ∃ z : Extension (inputs b a I) (earlyBA f s),
      (∀ g, ((Atlas.motion (paletteSet f s)).act.append (tupleMotion b a hb ha I)).map g z = z) ∧
      rebase _ (earlyMap f s) z ≠ ⊥ ∧ rebase _ (earlyMap f s) z ≤ v := by
  classical
  exact finite_limit_density b a hb ha (observation_union f)
    (fun _ => Atlas.compress b a hb ha) v nv fix


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
