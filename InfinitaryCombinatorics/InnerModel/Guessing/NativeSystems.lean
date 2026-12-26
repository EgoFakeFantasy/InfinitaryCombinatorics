import InfinitaryCombinatorics.InnerModel.Guessing.NativeSequence

/-! # Exact interpretations of G and W

The ambient cardinal of G is left arbitrary here for the regular
cardinal form of the ladder implications. At μ = χ⁺ its interpretation
is definitionally the native principle G(χ).
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

def GuessAt (μ : Cardinal.{u}) : Prop :=
  ∃ (D : Point μ → Set (Point μ)) (C : Set (Point μ)),
    (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
    ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ →
      ∀ X, ShelahGuessing.CofinalIn X γ → typeLT X = (ℵ₁ : Cardinal.{u}).ord →
        ∃ i < γ, #(D i ∩ X : Set (Point μ)) = ℵ₀

theorem objectG_iff [NoMaxOrder (Point μ)] :
    ObjectG (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.val μ.ord) ↔ GuessAt μ := by
  constructor
  · rintro ⟨F,E,seq,club,guess⟩
    obtain ⟨C,rfl⟩ := presented_subset club.1.1
    obtain ⟨D,read,count⟩ := read_sequence seq
    have hc := (ordinals.full_club_iff (inOrdinal C)).mp club
    rw [row_subset] at hc
    refine ⟨D,C,count,hc,?_⟩
    intro γ gc cof X co ty
    exact (priorHit_iff seq read γ X).mp (guess _ ((point_subset_iff _ _).mpr gc)
      ((cofinality_one_iff _).mpr cof) _ ((test_iff γ X).mpr ⟨co,ty⟩))
  rintro ⟨D,C,count,club,guess⟩
  obtain ⟨F,seq,read⟩ := write_sequence count
  refine ⟨F,subset C,seq,?_,?_⟩
  · apply (ordinals.full_club_iff (inOrdinal C)).mpr
    rw [row_subset]
    exact club
  intro g gc cof x test
  obtain ⟨γ,m,rfl⟩ := (mem_subset C _).mp gc
  obtain ⟨X,rfl⟩ := below_point_presented test.1
  obtain ⟨co,ty⟩ := (test_iff γ X).mp test
  exact (priorHit_iff seq read γ X).mpr (guess γ m ((cofinality_one_iff γ).mp cof) X co ty)

theorem g_native_iff (hc : ℵ₀ ≤ χ) :
    ObjectG (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.val (Order.succ χ).ord) ↔ G χ := by
  let : NoMaxOrder (Level χ) := Cardinal.noMaxOrder (hc.trans (Order.le_succ _))
  exact objectG_iff

theorem w_native_iff (hc : ℵ₀ ≤ χ) :
    ObjectW (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.val (Order.succ χ).ord) ↔ W χ := by
  let : NoMaxOrder (Level χ) := Cardinal.noMaxOrder (hc.trans (Order.le_succ _))
  constructor
  · rintro ⟨F,E,seq,club,cover⟩
    obtain ⟨C,rfl⟩ := presented_subset club.1.1
    obtain ⟨D,read,count⟩ := read_sequence seq
    have h := (ordinals.full_club_iff (inOrdinal C)).mp club
    rw [row_subset] at h
    refine ⟨D,C,count,h,?_⟩
    intro γ gc cof
    obtain ⟨a,cov⟩ := cover _ ((point_subset_iff _ _).mpr gc) ((cofinality_one_iff _).mpr cof)
    obtain ⟨A,rfl⟩ := below_point_presented cov.1
    exact ⟨A,(priorCover_iff seq read γ A).mp cov⟩
  rintro ⟨D,C,count,club,cover⟩
  obtain ⟨F,seq,read⟩ := write_sequence count
  refine ⟨F,subset C,seq,?_,?_⟩
  · apply (ordinals.full_club_iff (inOrdinal C)).mpr
    rw [row_subset]
    exact club
  intro g gc cof
  obtain ⟨γ,m,rfl⟩ := (mem_subset C _).mp gc
  obtain ⟨A,cov⟩ := cover γ m ((cofinality_one_iff _).mp cof)
  exact ⟨subset A,(priorCover_iff seq read γ A).mpr cov⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
