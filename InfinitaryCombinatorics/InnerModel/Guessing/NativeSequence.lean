import InfinitaryCombinatorics.InnerModel.Guessing.NativePr
import InfinitaryCombinatorics.InnerModel.Guessing.Systems
import InfinitaryCombinatorics.Constructible.DiamondGraph

/-! # Reading arbitrary countable-set sequences in the full graph universe

All coordinates are decoded, and in the reverse direction one set
represents the whole native function. The target point and the test
remain arbitrary in the hit and cover comparisons.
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
variable {D : Point μ → Set (Point μ)} {F : V.{u}.Domain}

theorem coded_subset_iff {A B : Set α.ToType} :
    V.MemberSubset (subset A) (subset B) ↔ A ⊆ B := by
  constructor
  · exact fun h x hx => (point_subset_iff x B).mp (h _ ((point_subset_iff x A).mpr hx))
  intro h z m
  obtain ⟨i,hi,rfl⟩ := (mem_subset A _).mp m
  exact (point_subset_iff i B).mpr (h hi)

theorem cofinality_one_iff (γ : α.ToType) :
    V.IsCofinality (pairs zf) (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.point γ) ↔
      Order.cof (Iio γ) = ℵ₁ := by
  rw [point_cofinality_iff]
  exact ⟨fun h => ord_injective h.2,
    fun h => ⟨limit_of_cof (aleph0_lt_aleph_one.le.trans_eq h.symm),congrArg Cardinal.ord h⟩⟩

theorem test_iff [NoMaxOrder α.ToType] (γ : α.ToType) (X : Set α.ToType) :
    Test (pairs zf) (ordinals.val (ℵ₁ : Cardinal.{u}).ord) (ordinals.point γ) (subset X) ↔
      ShelahGuessing.CofinalIn X γ ∧ typeLT X = (ℵ₁ : Cardinal.{u}).ord :=
  (and_congr (subset_below_iff X γ)
    (and_congr (point_accumulation γ X) (ofType_iff X ℵ₁))).trans and_assoc.symm

theorem below_point_presented {γ : α.ToType} {x : V.{u}.Domain}
    (h : V.MemberSubset x (ordinals.point γ)) : ∃ A : Set α.ToType, x = subset A :=
  presented_subset (fun z m => ordinals.transitive _ _ (ordinals.point_mem γ) z (h z m))

def ReadsSequence (D : Point μ → Set (Point μ)) (F : V.{u}.Domain) :=
  ∀ i, V.PairMember (pairs zf) (ordinals.point i) (subset (D i)) F

theorem read_sequence (seq : Sequence (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
    (ordinals.val μ.ord) F) :
    ∃ D : Point μ → Set (Point μ), ReadsSequence D F ∧ ∀ i, #(D i) = ℵ₀ := by
  obtain ⟨_,fn⟩ := seq.1
  have get (i : Point μ) : ∃ T : Set (Point μ),
      V.PairMember (pairs zf) (ordinals.point i) (subset T) F ∧ #T = ℵ₀ := by
    obtain ⟨t,_,it⟩ := fn.2.2 _ (ordinals.point_mem i)
    obtain ⟨T,rfl⟩ := presented_subset (seq.2 _ _ it).1
    exact ⟨T,it,(subset_size_iff _ _).mp (seq.2 _ _ it).2⟩
  choose D read count using get
  exact ⟨D,read,count⟩

theorem write_sequence (count : ∀ i, #(D i) = ℵ₀) :
    ∃ F, Sequence (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val μ.ord) F ∧ ReadsSequence D F := by
  let a := Presents.ordinal μ.ord
  let f := fun i : Point μ => subset (D i)
  let F := graph a.code f
  have fn : V.IsSetFunctionFromTo (pairs zf) F (ordinals.val μ.ord) (collect f) :=
    fn0_function_l (ZF.modelsKP zf) (Universe.function (g := f) a.inj a.mem
      (fun i => (mem_collect f _).mpr ⟨i,rfl⟩))
  refine ⟨F,⟨⟨_,fn⟩,?_⟩,?_⟩
  · intro x t edge
    obtain ⟨i,rfl,rfl⟩ := (entry a.code f _ _).mp edge
    exact ⟨inOrdinal (D i),(subset_size_iff _ _).mpr (count i)⟩
  intro i
  exact (entry a.code f _ _).mpr ⟨i,rfl,rfl⟩

theorem priorHit_iff (seq : Sequence (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
    (ordinals.val μ.ord) F) (read : ReadsSequence D F) (γ : Point μ) (X : Set (Point μ)) :
    PriorHit (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) F
      (ordinals.point γ) (subset X) ↔
      ∃ i < γ, #(D i ∩ X : Set (Point μ)) = ℵ₀ := by
  obtain ⟨_,fn⟩ := seq.1
  constructor
  · rintro ⟨j,jg,t,jt,hit⟩
    obtain ⟨i,ig,rfl⟩ := ordinals.below jg
    rw [fn.1.2 _ _ _ jt (read i)] at hit
    exact ⟨i,ig,(hit_iff _ _).mp hit⟩
  rintro ⟨i,ig,hit⟩
  exact ⟨_,ordinals.point_lt.mpr ig,_,read i,(hit_iff _ _).mpr hit⟩

theorem priorCover_iff [NoMaxOrder (Point μ)]
    (seq : Sequence (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val μ.ord) F) (read : ReadsSequence D F) (γ : Point μ) (A : Set (Point μ)) :
    PriorCover (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) F
      (ordinals.point γ) (subset A) ↔
      ShelahGuessing.CofinalIn A γ ∧ ∀ B ⊆ A, #B = ℵ₀ →
        ∃ i < γ, D i ⊆ Iio γ ∧ B ⊆ D i := by
  obtain ⟨_,fn⟩ := seq.1
  constructor
  · rintro ⟨sub,acc,cover⟩
    refine ⟨⟨(subset_below_iff _ _).mp sub,(point_accumulation _ _).mp acc⟩,?_⟩
    intro B ba eq
    obtain ⟨j,jg,t,jt,tg,bt⟩ := cover _ ⟨coded_subset_iff.mpr ba,(subset_size_iff B _).mpr eq⟩
    obtain ⟨i,ig,rfl⟩ := ordinals.below jg
    rw [fn.1.2 _ _ _ jt (read i)] at tg bt
    exact ⟨i,ig,(subset_below_iff _ _).mp tg,coded_subset_iff.mp bt⟩
  rintro ⟨⟨sub,acc⟩,cover⟩
  refine ⟨(subset_below_iff _ _).mpr sub,(point_accumulation _ _).mpr acc,?_⟩
  rintro b ⟨ba,eq⟩
  obtain ⟨B,rfl⟩ := presented_subset (fun z m => inOrdinal A z (ba z m))
  obtain ⟨i,ig,tg,bt⟩ := cover B (coded_subset_iff.mp ba) ((subset_size_iff B _).mp eq)
  exact ⟨_,ordinals.point_lt.mpr ig,_,read i,(subset_below_iff _ _).mpr tg,coded_subset_iff.mpr bt⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
