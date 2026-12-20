import InfinitaryCombinatorics.InnerModel.Spectrum.ReadGenerators

/-! # Initial segments as a simultaneous system -/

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
variable {X : Type u} {A B F : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {κ τ : Cardinal.{u}}

theorem initial_iff :
    AtMost (pairs zf) A (labelCode e a) (ordinals.val τ.ord) B ↔
      B = e.ofSet {i | a i ≤ τ} := by
  have test x : (V.mem x A ∧ ∃ r, V.PairMember (pairs zf) x r (labelCode e a) ∧
      V.MemberSubset r (ordinals.val τ.ord)) ↔ V.mem x (e.ofSet {i | a i ≤ τ}) := by
    rw [e.inSet]
    constructor
    · rintro ⟨_, r, xr, rt⟩
      obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
      exact ⟨i, ord_le_ord.mp (ordinals.le.mp rt), rfl⟩
    rintro ⟨i, hi, rfl⟩
    exact ⟨e.point i, _, labelEntry e a i, ordinals.le.mpr (ord_le_ord.mpr hi)⟩
  exact ⟨fun h => zf.1.eq_of_same_members _ _ fun x => (h x).trans (test x),
    fun eq x => by rw [eq]; exact (test x).symm⟩

theorem closed_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) (S : Set X) :
    Closed (pairs zf) (ordinals.val Ordinal.omega0) A (labelCode e a) F (e.ofSet S) ↔
      pcfClosure a S = S := by
  constructor
  · intro h
    ext i
    exact (support_iff e hr below space S).symm.trans
      ((h _ _ (labelEntry e a i)).symm.trans (e.belongs S i))
  intro h x r xr
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  rw [e.belongs, support_iff e hr below space]
  exact (Set.ext_iff.mp h i).symm

theorem nested_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) (S : Set X) :
    Nested (pairs zf) (ordinals.val Ordinal.omega0) A (labelCode e a) F (e.ofSet S) ↔
      ∀ σ, OnSupport a S σ → {i | a i ≤ σ} ⊆ S := by
  constructor
  · intro h σ hs
    exact (Products.subset_iff e).mp (h _ _ ((initial_iff e).mpr rfl)
      ((support_iff e hr below space S).mpr hs))
  intro h s D cut hs
  obtain ⟨σ, rfl⟩ := initial hs.1.1
  rw [(initial_iff e).mp cut]
  exact (Products.subset_iff e).mpr (h σ ((support_iff e hr below space S).mp hs))

end InfinitaryCombinatorics.DoddJensen.Spectrum
