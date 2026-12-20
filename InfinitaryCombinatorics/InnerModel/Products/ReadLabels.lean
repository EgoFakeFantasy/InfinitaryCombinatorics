import InfinitaryCombinatorics.InnerModel.Products.Sentence
import InfinitaryCombinatorics.InnerModel.PresentedSets
import InfinitaryCombinatorics.InnerModel.NativeStrict
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-! # Index sets and regular labels in the graph universe

A cardinal in a label is an ordinal object. Sections will be indexed by
the small type presenting the given domain. This avoids indexing a
product by the type of all internal sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject

theorem present (A : V.{u}.Domain) : ∃ X : Type u, Nonempty (Presents X A) := by
  obtain ⟨k, ck, F, inj, onto⟩ := ZFC.cardinal_rep_l (pairs zf) sg_project_zfc A
  obtain ⟨κ, rfl⟩ := initial ck
  let e := Presents.ordinal κ.ord
  choose f mem edge using fun i => inj.1.2.2 _ (e.point i)
  refine ⟨Point κ, ⟨⟨f, ?_, ?_⟩⟩⟩
  · intro i j eq
    exact e.inj (inj.2 _ _ _ (edge i) (eq.symm ▸ edge j))
  intro x
  constructor
  · intro m
    obtain ⟨a, am, ax⟩ := onto x m
    obtain ⟨i, rfl⟩ := (e.mem _).mp am
    exact ⟨i, inj.1.1.2 _ _ _ ax (edge i)⟩
  rintro ⟨i, rfl⟩
  exact mem i

theorem presentType (X : Type u) : Nonempty (Presents X (ordinals.val (#X).ord)) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #X)
  let a := Presents.ordinal (#X).ord
  refine ⟨⟨fun i => a.code (e.symm i), a.inj.comp e.symm.injective, ?_⟩⟩
  intro z
  rw [a.mem]
  exact ⟨fun ⟨i, m⟩ => ⟨e i, by simpa using m⟩, fun ⟨i, m⟩ => ⟨e.symm i, m⟩⟩

variable {X : Type u} {A R F : V.{u}.Domain} (e : Presents X A)
  {μ : Cardinal.{u}} {a : X → Cardinal.{u}}

def labelCode (a : X → Cardinal.{u}) : V.{u}.Domain :=
  graph e.code fun i => ordinals.val (a i).ord

theorem labelEntry (a : X → Cardinal.{u}) (i : X) :
    V.PairMember (pairs zf) (e.code i) (ordinals.val (a i).ord) (labelCode e a) :=
  (entry e.code (fun j => ordinals.val (a j).ord) _ _).mpr ⟨i, rfl, rfl⟩

theorem labelFn (below : ∀ i, a i < μ) :
    V.IsSetFunctionFromTo (pairs zf) (labelCode e a) A (ordinals.val μ.ord) :=
  fn0_function_l (ZF.modelsKP zf) (Universe.function (g := fun i => ordinals.val (a i).ord)
    e.inj e.mem (fun i => ordinals.into (ord_lt_ord.mpr (below i))))

theorem labels_of_regular (reg : ∀ i, (a i).IsRegular) (below : ∀ i, a i < μ) :
    Labels (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val μ.ord) A (labelCode e a) := by
  refine ⟨labelFn e below, ?_⟩
  intro x r xr
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  exact ⟨ordinals.infinite (reg i).aleph0_le, ordinals.regular (reg i)⟩

theorem regular_read {τ : Cardinal.{u}} (inf : V.IsInfiniteCardinal (pairs zf)
    (ordinals.val Ordinal.omega0) (ordinals.val τ.ord))
    (cf : V.IsCofinality (pairs zf) (ordinals.val τ.ord) (ordinals.val τ.ord)) :
    τ.IsRegular := by
  have hi := card_le_iff.mp inf.2
  rw [← ord_aleph0, card_ord, card_ord] at hi
  exact ⟨hi, (ord_injective (ordinals.injective (cofinality_read cf))).le⟩

theorem labels_read (lab : Labels (pairs zf) (ordinals.val Ordinal.omega0)
    (ordinals.val μ.ord) A R) :
    ∃ a : X → Cardinal.{u}, (∀ i, (a i).IsRegular) ∧ (∀ i, a i < μ) ∧ R = labelCode e a := by
  have get (i : X) : ∃ d : Cardinal.{u}, d.IsRegular ∧ d < μ ∧
      V.PairMember (pairs zf) (e.code i) (ordinals.val d.ord) R := by
    obtain ⟨r, rm, ir⟩ := lab.1.2.2 _ (e.point i)
    obtain ⟨inf, cf⟩ := lab.2 _ _ ir
    obtain ⟨d, rfl⟩ := initial inf.1
    exact ⟨d, regular_read inf cf, ord_lt_ord.mp (ordinals.lt.mp rm), ir⟩
  choose a reg below edge using get
  refine ⟨a, reg, below, lab.1.1.1.eq_of_pairMember_iff zf.1 (labelFn e below).1.1 ?_⟩
  intro x r
  constructor
  · intro xr
    obtain ⟨i, rfl⟩ := (e.mem _).mp (lab.1.input_mem_of_pairMember xr)
    rw [lab.1.1.2 _ _ _ xr (edge i)]
    exact labelEntry e a i
  intro xr
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  exact edge i

theorem unbounded_iff :
    Unbounded (pairs zf) (ordinals.val μ.ord) (labelCode e a) ↔
      ∀ ξ < μ, ∃ i, ξ < a i := by
  constructor
  · intro h ξ lt
    obtain ⟨x, r, xr, high⟩ := h _ (ordinals.into (ord_lt_ord.mpr lt))
    obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
    exact ⟨i, ord_lt_ord.mp (ordinals.lt.mp high)⟩
  intro h x xm
  obtain ⟨ξ, lt, rfl⟩ := (ordinals.members _ _).mp xm
  obtain ⟨i, high⟩ := h ξ.card (lt_ord.mp lt)
  exact ⟨_, _, labelEntry e a i, ordinals.into (lt_ord.mpr high)⟩

end InfinitaryCombinatorics.DoddJensen.Products
