import InfinitaryCombinatorics.InnerModel.StrictSentence
import InfinitaryCombinatorics.InnerModel.SmallFamilies
import InfinitaryCombinatorics.PCF.StrictCovPP

/-! # Reading strict covers and their subfamilies

A chosen subfamily inside the model can vary with each request. Decode
that subfamily by membership, recover its original code, and only then
compare its size and the union of its blocks.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF

variable {κ θ σ τ : Cardinal.{u}} {α : Ordinal.{u}}

theorem Presents.smaller_iff {X : Type u} {A : V.{u}.Domain} (p : Presents X A) :
    Smaller (pairs zf) A (ordinals.val τ.ord) ↔ #X < τ := by
  constructor
  · rintro ⟨i, m, h⟩
    obtain ⟨β, lt, rfl⟩ := (ordinals.members _ _).mp m
    have e := (p.le_iff (Presents.ordinal _)).mp h
    rw [mk_toType] at e
    exact e.trans_lt (lt_ord.mp lt)
  intro h
  exact ⟨_, ordinals.into (ord_lt_ord.mpr h), (p.bound_iff _).mpr le_rfl⟩

theorem oneBelow_iff : OneBelow (ordinals.val σ.ord) ↔ 1 < σ := by
  constructor
  · rintro ⟨a, ma, b, ba, _⟩
    obtain ⟨β, lt, rfl⟩ := (ordinals.members _ _).mp ma
    obtain ⟨γ, gb, _⟩ := (ordinals.members _ _).mp ba
    have hb : (1 : Ordinal.{u}) ≤ β := by
      simpa using Order.succ_le_iff.mpr (show (0 : Ordinal.{u}) < β from zero_le.trans_lt gb)
    simpa only [Ordinal.card_one] using lt_ord.mp (hb.trans_lt lt)
  intro h
  exact ⟨_, ordinals.into (ord_lt_ord.mpr h), _,
    ordinals.into (ord_lt_ord.mpr zero_lt_one), id⟩

theorem subfamily_iff {P Q : Set (Set α.ToType)} :
    V.MemberSubset (family Q) (family P) ↔ Q ⊆ P := by
  constructor
  · intro h S m
    obtain ⟨T, t, e⟩ := (mem_family _ _).mp (h _ ((mem_family _ _).mpr ⟨S, m, rfl⟩))
    exact (subset_inj e).symm ▸ t
  intro h x m
  obtain ⟨Y, hy, rfl⟩ := (mem_family _ _).mp m
  exact (mem_family _ _).mpr ⟨Y, h hy, rfl⟩

theorem covered_iff {X : Set α.ToType} {P : Set (Set α.ToType)} :
    (∀ x, V.mem x (subset X) → ∃ y, V.mem y (family P) ∧ V.mem x y) ↔ X ⊆ ⋃₀ P := by
  constructor
  · intro h i hi
    obtain ⟨y, m, iy⟩ := h _ ((mem_subset X _).mpr ⟨i, hi, rfl⟩)
    obtain ⟨Y, hy, rfl⟩ := (mem_family _ _).mp m
    obtain ⟨j, hj, e⟩ := (mem_subset _ _).mp iy
    exact mem_sUnion.mpr ⟨Y, hy, (ordinals.point_inj e).symm ▸ hj⟩
  intro h x m
  obtain ⟨i, hi, rfl⟩ := (mem_subset _ _).mp m
  obtain ⟨Y, hy, iy⟩ := mem_sUnion.mp (h hi)
  exact ⟨_, (mem_family _ _).mpr ⟨Y, hy, rfl⟩, (mem_subset _ _).mpr ⟨i, iy, rfl⟩⟩

theorem strictFamily_iff (P : Set (Set (Point κ))) :
    StrictFamily (pairs zf) (ordinals.val κ.ord) (ordinals.val θ.ord)
      (ordinals.val σ.ord) (family P) ↔
      (∀ B ∈ P, #B < κ) ∧ ∀ X : Set (Point κ), #X < θ →
        ∃ D : Set (Set (Point κ)), D ⊆ P ∧ #D < σ ∧ X ⊆ ⋃₀ D := by
  constructor
  · rintro ⟨small, cover⟩
    refine ⟨fun B m => (setPresentation B).smaller_iff.mp
      (small _ ((mem_family _ _).mpr ⟨B, m, rfl⟩)).2, ?_⟩
    intro X hx
    obtain ⟨D, sub, sz, cv⟩ := cover _ (inOrdinal X) ((setPresentation X).smaller_iff.mpr hx)
    have e := family_read (F := D) (θ := κ.ord)
      (fun y m => (small y (sub y m)).1)
    rw [← e] at sub sz cv
    exact ⟨_, subfamily_iff.mp sub, (familyPresentation _).smaller_iff.mp sz, covered_iff.mp cv⟩
  rintro ⟨small, cover⟩
  constructor
  · intro y m
    obtain ⟨Y, hy, rfl⟩ := (mem_family _ _).mp m
    exact ⟨inOrdinal Y, (setPresentation Y).smaller_iff.mpr (small _ hy)⟩
  intro x sub sz
  have e := subset_row sub
  rw [← e] at sz ⊢
  obtain ⟨D, dp, m, cv⟩ := cover _ ((setPresentation _).smaller_iff.mp sz)
  exact ⟨family D, subfamily_iff.mpr dp, (familyPresentation D).smaller_iff.mpr m,
    covered_iff.mpr cv⟩

theorem strictValue_iff (ht : θ ≤ κ) (hs : 1 < σ) :
    StrictValue (pairs zf) (ordinals.val κ.ord) (ordinals.val θ.ord)
      (ordinals.val σ.ord) (ordinals.val τ.ord) ↔ strictCov (Point κ) κ θ σ = τ := by
  have spec := strictCov_spec (X := Point κ) ht hs
  constructor
  · rintro ⟨⟨P, size, h⟩, low⟩
    have e := family_read (θ := κ.ord) (F := P) (fun x m => (h.1 x m).1)
    rw [← e] at h size
    refine le_antisymm (spec.2 ⟨_, ((familyPresentation _).bound_iff _).mp size,
      (strictFamily_iff _).mp h⟩) ?_
    obtain ⟨Q, q, cov⟩ := show StrictCoverBound _ _ _ _ _ from spec.1
    have l := ((Presents.ordinal _).le_iff (familyPresentation Q)).mp
      (low _ ((strictFamily_iff Q).mpr cov))
    rw [mk_ord_toType] at l
    exact l.trans q
  intro e
  obtain ⟨P, p, cov⟩ := show StrictCoverBound _ _ _ _ _ from spec.1
  refine ⟨⟨family P, ((familyPresentation P).bound_iff _).mpr (p.trans_eq e),
    (strictFamily_iff P).mpr cov⟩, ?_⟩
  intro Q h
  have eq := family_read (θ := κ.ord) (F := Q) (fun x m => (h.1 x m).1)
  rw [← eq] at h ⊢
  apply ((Presents.ordinal _).le_iff (familyPresentation _)).mpr
  rw [mk_ord_toType, ← e]
  exact spec.2 ⟨_, le_rfl, (strictFamily_iff _).mp h⟩

end InfinitaryCombinatorics.DoddJensen
