import Formalizations.UniversalNull.ForestAtlas
import Formalizations.UniversalNull.PrefixBase

/-! Finite observation of the labels includes the entire set of available
colours above the common prefix. That set is locally constant. -/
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
variable (s : Finset T)


abbrev Colours (s : Finset T) := ↥s → Bool

open Classical in
def colour (z : Point T) : Colours s := fun i => decide (z i.val)

theorem colour_iff (z : Point T) (i : ↥s) : colour s z i = true ↔ z i.val := by
  simp [colour]

theorem colour_cont : Continuous (colour s) := by
  apply continuous_pi
  intro i
  rw [continuous_bool_rng true]
  have e : (fun z : Point T => colour s z i) ⁻¹' {true} = traceSet i.val :=
    Set.ext fun z => colour_iff s z i
  rw [e]
  exact (stoneLabel i.val).property

def palette (r : Point R) : Set (Colours s) := colour s '' {z | rootOf f z = r}

theorem palette_iff (r : Point R) (c : Colours s) :
    c ∈ palette f s r ↔ ∃ z, rootOf f z = r ∧ colour s z = c := Iff.rfl

theorem palette_colour (c : Colours s) : IsClopen {r | c ∈ palette f s r} := by
  have e : {r | c ∈ palette f s r} = rootOf f '' (colour s ⁻¹' {c}) := by
    ext r
    change (∃ z, rootOf f z = r ∧ colour s z = c) ↔ ∃ z, colour s z = c ∧ rootOf f z = r
    simp only [and_comm]
  rw [e]
  have k := (isClopen_discrete ({c} : Set (Colours s))).preimage (colour_cont s)
  exact ⟨(k.1.isCompact.image (rootOf_cont f)).isClosed,rootOf_open f _ k.2⟩

theorem palette_clopen (P : Set (Colours s)) :
    IsClopen {r | palette f s r = P} := by
  classical
  have e : {r | palette f s r = P} = ⋂ c, {r | c ∈ palette f s r ↔ c ∈ P} := by
    ext r
    simp only [mem_setOf_eq,mem_iInter]
    exact Set.ext_iff
  rw [e]
  apply isClopen_iInter_of_finite
  intro c
  by_cases h : c ∈ P
  · simpa only [h,iff_true] using palette_colour f s c
  simp only [h,iff_false]
  exact (palette_colour f s c).compl

abbrev Palettes := ↥(range (palette f s))
abbrev paletteSet (i : Palettes f s) := ↥i.val
abbrev Observations := Atlas (paletteSet f s)

def palIndex (r : Point R) : Palettes f s := ⟨_,mem_range_self r⟩

theorem palette_live (hi : Function.Injective f) (i : Palettes f s) :
    Nonempty (paletteSet f s i) := by
  obtain ⟨_,r,rfl⟩ := i
  obtain ⟨z,e⟩ := rootOf_onto f hi r
  exact ⟨⟨_,z,e,rfl⟩⟩

def observe (x : Grove f) : Observations f s :=
  (Atlas.inc (C := paletteSet f s) (palIndex f s x.root)).map
    ⟨fun y => ⟨colour s (x.tree.val y),_,x.agree y,rfl⟩⟩

def obsColour (p : Observations f s) (y : Input) : Colours s := (p.2.val y).val

theorem obsColour_eq (x : Grove f) (y : Input) :
    obsColour f s (observe f s x) y = colour s (x.tree.val y) := rfl

theorem observe_ext (p q : Observations f s) (e : p.1.val = q.1.val)
    (k : ∀ y, obsColour f s p y = obsColour f s q y) : p = q := by
  obtain ⟨i,⟨v⟩⟩ := p
  obtain ⟨j,⟨w⟩⟩ := q
  obtain rfl := Subtype.ext (show i.val = j.val from e)
  have h : v = w := funext fun y => Subtype.ext (k y)
  rw [h]

theorem observe_surj : Function.Surjective (observe f s) := by
  rintro ⟨⟨_,r,rfl⟩,w⟩
  choose z hz eq using fun y => (palette_iff f s r _).mp (w.val y).property
  exact ⟨⟨r,⟨z⟩,hz⟩,observe_ext f s _ _ rfl eq⟩

open Classical in
def reduceColour {i : Palettes f s} (c : paletteSet f s i)
    (v : Colours s) : paletteSet f s i := if h : v ∈ i.val then ⟨v,h⟩ else c

theorem reduceColour_val {i : Palettes f s} (c : paletteSet f s i)
    (v : Colours s) (h : v ∈ i.val) : (reduceColour f s c v).val = v := by
  simp [reduceColour,h]

theorem observe_const {i : Palettes f s} (c : paletteSet f s i)
    (x : Grove f) (h : palette f s x.root = i.val) :
    observe f s x = (Atlas.inc (C := paletteSet f s) i).map
      (forestMap (reduceColour f s c ∘ colour s) x.tree) := by
  apply observe_ext f s _ _ h
  intro y
  exact (reduceColour_val f s c _ (h ▸ (show colour s (x.tree.val y) ∈ palette f s x.root from
    ⟨_,x.agree y,rfl⟩))).symm

theorem observe_cont : Continuous (observe f s) := by
  apply continuous_def.mpr
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let i := palIndex f s x.root
  let d : paletteSet f s i := (observe f s x).2.val (0,fun _ => false)
  let m := (Atlas.inc (C := paletteSet f s) i).map ∘
    forestMap (reduceColour f s d ∘ colour s) ∘ (Grove.tree (f := f))
  have cm : Continuous m := (Atlas.inc i).cont.comp
    ((forestMap_cont _ (continuous_of_discreteTopology.comp (colour_cont s))).comp Grove.tree_cont)
  have e (z : Grove f) (k : palette f s z.root = i.val) : observe f s z = m z :=
    observe_const f s d z k
  refine ⟨_,?_,((palette_clopen f s i.val).2.preimage Grove.root_cont).inter
    (h.preimage cm),rfl,?_⟩
  · intro z hz
    change observe f s z ∈ U
    rw [e z hz.1]
    exact hz.2
  change m x ∈ U
  rwa [← e x rfl]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
