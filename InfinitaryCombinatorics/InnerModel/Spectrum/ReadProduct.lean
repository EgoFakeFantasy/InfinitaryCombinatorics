import InfinitaryCombinatorics.InnerModel.Spectrum.ReadUltra
import InfinitaryCombinatorics.InnerModel.Spectrum.Accumulation

/-! # Products with any ordinal bound on the labels -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products
variable {X : Type u} {A F R K : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {μ κ τ : Cardinal.{u}}

/-- Increasing the bound does not change the set of sections. The
section condition itself puts each value below its original label. -/
theorem presentProduct (ord : V.IsOrdinal K)
    (lab : Labels (pairs zf) (ordinals.val Ordinal.omega0) K A R)
    (prog : Progressive (pairs zf) A R) (sp : Space (pairs zf) K A R F) :
    ∃ (κ : Cardinal.{u}) (b : X → Cardinal.{u}),
      (∀ i, (b i).IsRegular) ∧ (∀ i, b i < κ) ∧ (∀ i, #X < b i) ∧
      R = labelCode e b ∧ Space (pairs zf) (ordinals.val κ.ord) A R F := by
  obtain ⟨T, next⟩ := ZF.exists_hartogsNumber zf (pairs zf) K
  obtain ⟨κ, rfl⟩ := initial (next.isCardinal zf (pairs zf))
  have km := (next.2 K ord).mpr
    (ZF.exists_inclusionInjection zf (pairs zf) (source := K) (fun _ m => m))
  have sub := next.1.transitive K km
  have wide : Labels (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val κ.ord) A R :=
    ⟨lab.1.mono_target_l (pairs zf) sub, lab.2⟩
  obtain ⟨b, hr, below, eq⟩ := labels_read e wide
  refine ⟨κ, b, hr, below, (progressive_iff e).mp (eq ▸ prog), eq, ?_⟩
  intro f
  rw [sp f]
  refine ⟨fun row => ⟨row.1.mono_target_l (pairs zf) sub, row.2⟩, ?_⟩
  intro row
  refine ⟨⟨row.1.1, row.1.2.1, ?_⟩, row.2⟩
  intro i m
  obtain ⟨r, rk, ir⟩ := lab.1.2.2 i m
  obtain ⟨x, _, ix⟩ := row.1.2.2 i m
  exact ⟨x, ord.transitive r rk x (row.2 i r x ir ix), ix⟩

theorem bound (a : X → Cardinal.{u}) : ∃ κ, ∀ i, a i < κ := by
  obtain ⟨κ, high⟩ := Cardinal.bddAbove_of_small (s := range a)
  exact ⟨Order.succ κ, fun i => (high (mem_range_self i)).trans_lt (Order.lt_succ _)⟩

theorem accumulates_iff :
    Accumulates (pairs zf) (labelCode e a) (ordinals.val μ.ord) ↔ FactorLimit a μ := by
  constructor
  · rintro ⟨_, ⟨x, xm⟩, high⟩
    obtain ⟨α, lt, _⟩ := (ordinals.members _ _).mp xm
    refine ⟨zero_le.trans_lt (lt_ord.mp lt), ?_⟩
    intro ξ h
    obtain ⟨i, r, ir, xr, rm⟩ := high _ (ordinals.into (ord_lt_ord.mpr h))
    obtain ⟨j, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp ir
    exact ⟨j, ord_lt_ord.mp (ordinals.lt.mp xr), ord_lt_ord.mp (ordinals.lt.mp rm)⟩
  rintro ⟨pos, high⟩
  refine ⟨ordinals.ordinal _, ⟨_, ordinals.into (ord_lt_ord.mpr pos)⟩, ?_⟩
  intro x xm
  obtain ⟨ξ, lt, rfl⟩ := (ordinals.members _ _).mp xm
  obtain ⟨i, hi, lo⟩ := high _ (lt_ord.mp lt)
  exact ⟨_, _, labelEntry e a i, ordinals.into (lt_ord.mpr hi), ordinals.into (ord_lt_ord.mpr lo)⟩

theorem expected_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ) :
    Expected (pairs zf) (labelCode e a) (ordinals.val τ.ord) ↔
      τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ τ = Order.succ μ := by
  constructor
  · rintro (⟨x, xt⟩ | ⟨m, acc, next⟩)
    · obtain ⟨i, _, eq⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xt
      exact Or.inl ⟨i, ord_injective (ordinals.injective eq.symm)⟩
    obtain ⟨μ, rfl⟩ := initial (limitCardinal sg_project_zfc (labels_of_regular e hr below) acc)
    exact Or.inr ⟨μ, (accumulates_iff e).mp acc,
      ord_injective (ordinals.injective (unique_hartogs next (hartogs μ)))⟩
  rintro (⟨i, rfl⟩ | ⟨μ, lim, rfl⟩)
  · exact Or.inl ⟨_, labelEntry e a i⟩
  exact Or.inr ⟨_, (accumulates_iff e).mpr lim, hartogs μ⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
