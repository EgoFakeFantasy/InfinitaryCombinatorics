import InfinitaryCombinatorics.InnerModel.Guessing.NativeSystems
import InfinitaryCombinatorics.Principles.ShelahGuessing.Ladders

/-! # Reading the stationary almost disjoint ladder system

The domain of the internal graph is exactly the stationary set.
The native function can be extended by the empty set off that domain.
The intersection requirement reads as actual finiteness.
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

def LaddersAt (μ : Cardinal.{u}) : Prop :=
  ∃ (S : Set (Point μ)) (A : Point μ → Set (Point μ)), IsStationary S ∧
    (∀ δ ∈ S, Order.cof (Iio δ) = ℵ₁ ∧ ShelahGuessing.CofinalIn (A δ) δ ∧
      typeLT (A δ) = (ℵ₁ : Cardinal.{u}).ord) ∧
    ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite

theorem thin_iff (A B : Set α.ToType) :
    Thin (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (subset A) (subset B) ↔
      (A ∩ B).Finite := by
  rw [← lt_aleph0_iff_set_finite,← below_size_iff (setPresentation (A ∩ B)) ℵ₀]
  constructor
  · rintro ⟨U,cap,h⟩
    have e := zf.1.eq_of_same_members U _ (fun z => (cap z).trans (subset_inter_iff A B z).symm)
    exact e ▸ h
  exact fun h => ⟨_,subset_inter_iff A B,h⟩

theorem objectLadders_iff [NoMaxOrder (Point μ)] :
    ObjectLadders (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.val μ.ord) ↔ LaddersAt μ := by
  constructor
  · rintro ⟨s,F,stat,⟨_,fn⟩,tests,ad⟩
    obtain ⟨S,rfl⟩ := presented_subset stat.1
    have get (γ : Point μ) : ∃ X : Set (Point μ), γ ∈ S →
        V.PairMember (pairs zf) (ordinals.point γ) (subset X) F := by
      by_cases h : γ ∈ S
      · obtain ⟨x,_,edge⟩ := fn.2.2 _ ((point_subset_iff _ _).mpr h)
        obtain ⟨X,rfl⟩ := below_point_presented (tests _ _ edge).2.1
        exact ⟨X,fun _ => edge⟩
      exact ⟨∅,fun m => (h m).elim⟩
    choose A read using get
    refine ⟨S,A,fun E he => (full_stationary_iff S).mp stat E he,?_,?_⟩
    · intro γ gs
      obtain ⟨cf,test⟩ := tests _ _ (read γ gs)
      exact ⟨(cofinality_one_iff γ).mp cf,(test_iff γ _).mp test⟩
    intro γ gs δ ds ne
    exact (thin_iff _ _).mp (ad _ _ _ _ (read γ gs) (read δ ds)
      (fun e => ne (ordinals.point_inj e)))
  rintro ⟨S,A,stat,tests,ad⟩
  let a := setPresentation S
  let f := fun γ : S => subset (A γ.val)
  let F := graph a.code f
  have fn : V.IsSetFunctionFromTo (pairs zf) F (subset S) (collect f) :=
    fn0_function_l (ZF.modelsKP zf) (Universe.function (g := f) a.inj a.mem
      (fun γ => (mem_collect f _).mpr ⟨γ,rfl⟩))
  refine ⟨subset S,F,(full_stationary_iff S).mpr (fun _ c => stat c),⟨_,fn⟩,?_,?_⟩
  · intro g x edge
    obtain ⟨γ,rfl,rfl⟩ := (entry a.code f _ _).mp edge
    obtain ⟨cf,test⟩ := tests γ.val γ.property
    exact ⟨(cofinality_one_iff γ.val).mpr cf,(test_iff γ.val _).mpr test⟩
  intro g x d y left right ne
  obtain ⟨γ,rfl,rfl⟩ := (entry a.code f _ _).mp left
  obtain ⟨δ,rfl,rfl⟩ := (entry a.code f _ _).mp right
  exact (thin_iff _ _).mpr (ad _ γ.property _ δ.property (fun e => ne (congrArg a.code (Subtype.ext e))))

theorem ladders_native_iff (hc : ℵ₀ ≤ χ) :
    ObjectLadders (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.val (Order.succ χ).ord) ↔
    StrongADLadders χ := by
  let : NoMaxOrder (Level χ) := Cardinal.noMaxOrder (hc.trans (Order.le_succ _))
  exact objectLadders_iff

end InfinitaryCombinatorics.DoddJensen.Guessing
