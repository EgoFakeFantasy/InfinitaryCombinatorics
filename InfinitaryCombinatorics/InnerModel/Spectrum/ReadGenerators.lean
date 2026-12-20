import InfinitaryCombinatorics.InnerModel.Spectrum.Statements
import InfinitaryCombinatorics.InnerModel.Spectrum.ReadProduct
import InfinitaryCombinatorics.PCF.SpectrumCharacterization

/-! # Reading threshold ideals and the generator equation

The native definition of the ideal tests arbitrary cofinal families.
Use the existing ultraproduct tcf theorem and the cofinal-family
comparison to pass to the equivalent test on supported regular lengths.
-/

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
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {κ τ : Cardinal.{u}}

theorem strictlyBelow_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) (S : Set X) :
    (∀ t, On (pairs zf) (ordinals.val Ordinal.omega0) A F (e.ofSet S) t →
      V.mem t (ordinals.val τ.ord)) ↔ (belowIdeal a τ).Small (· ∈ S) := by
  rw [below_iff_onSupport hr]
  constructor
  · intro h ρ support
    exact ord_lt_ord.mp (ordinals.lt.mp (h _
      ((support_iff e hr below space S).mpr support)))
  intro h t ht
  obtain ⟨ρ, rfl⟩ := initial ht.1.1
  have support := (support_iff e hr below space S).mp ht
  exact ordinals.into (ord_lt_ord.mpr (h ρ support))

theorem atMostLength_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) (S : Set X) :
    (∀ t, On (pairs zf) (ordinals.val Ordinal.omega0) A F (e.ofSet S) t →
      V.MemberSubset t (ordinals.val τ.ord)) ↔ (belowIdeal a (Order.succ τ)).Small (· ∈ S) := by
  rw [below_iff_onSupport hr]
  constructor
  · intro h ρ support
    exact Order.lt_succ_iff.mpr (ord_le_ord.mp (ordinals.le.mp
      (h _ ((support_iff e hr below space S).mpr support))))
  intro h t ht
  obtain ⟨ρ, rfl⟩ := initial ht.1.1
  have support := (support_iff e hr below space S).mp ht
  exact ordinals.le.mpr (ord_le_ord.mpr (Order.lt_succ_iff.mp (h ρ support)))

theorem setDiff (S B : Set X) (x : V.{u}.Domain) :
    V.mem x (e.ofSet (S \ B)) ↔ V.mem x (e.ofSet S) ∧ ¬ V.mem x (e.ofSet B) := by
  constructor
  · intro m
    obtain ⟨i, hi, rfl⟩ := (e.inSet _ x).mp m
    exact ⟨(e.belongs S i).mpr hi.1, fun h => hi.2 ((e.belongs B i).mp h)⟩
  rintro ⟨xs, no⟩
  obtain ⟨i, hi, rfl⟩ := (e.inSet _ x).mp xs
  exact (e.belongs _ i).mpr ⟨hi, fun h => no ((e.belongs B i).mpr h)⟩

theorem generates_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) (B : Set X) :
    Generates (pairs zf) (ordinals.val Ordinal.omega0) A F (ordinals.val τ.ord) (e.ofSet B) ↔
      PCF.Generates a τ B := by
  constructor
  · intro gen S
    rw [← atMostLength_iff e hr below space, ← strictlyBelow_iff e hr below space]
    exact gen _ _ (e.contained S) (setDiff e S B)
  intro gen D E sub diff
  obtain ⟨S, rfl⟩ := e.readSet sub
  have eq := zf.1.eq_of_same_members E (e.ofSet (S \ B)) fun i =>
    (diff i).trans (setDiff e S B i).symm
  rw [eq]
  exact (atMostLength_iff e (τ := τ) hr below space S).trans
    ((gen S).trans (strictlyBelow_iff e (τ := τ) hr below space (S \ B)).symm)

end InfinitaryCombinatorics.DoddJensen.Spectrum
