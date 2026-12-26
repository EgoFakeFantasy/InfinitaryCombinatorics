import InfinitaryCombinatorics.InnerModel.Lists.Statement
import InfinitaryCombinatorics.InnerModel.SmallCofinality

/-! # Reading complete lists at a point of the graph universe -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
open YesMetaZFC.SetTheory.Ideal
universe u


variable {χ : Cardinal.{u}} {θ δ : Ordinal.{u}} {x y : θ.ToType}

theorem limit_point_iff :
    V.IsLimitOrdinal (ordinals.point x) ↔ x ∈ StrictLimitPoints univ := by
  obtain ⟨S,s⟩ := Jensen.Square.limits zf (ordinals.val θ) (ordinals.ordinal θ)
  exact (Jensen.Square.limit_iff (ordinals.ordinal θ) (ordinals.point_mem x)).symm.trans
    ((s _).symm.trans (ordinals.at_limit s x))

theorem point_cofinality_iff :
    V.IsCofinality (pairs zf) (ordinals.val δ) (ordinals.point x) ↔
      x ∈ StrictLimitPoints univ ∧ (Order.cof (Iio x)).ord = δ := by
  constructor
  · intro h
    obtain ⟨_,seq⟩ := h.hasCofinalSequence
    refine ⟨limit_point_iff.mp seq.isLimitOrdinal,?_⟩
    rw [Order.cof_Iio]
    exact (ordinals.injective (cofinality_read h)).symm
  · rintro ⟨lim,eq⟩
    rw [Order.cof_Iio] at eq
    exact (cofinality_iff (limit_point_iff.mpr lim)).mpr (congrArg ordinals.val eq.symm)

theorem acc_point_iff (lt : y < x) (A : Set θ.ToType) :
    Oc_acc_d (M := V) (subset A) (ordinals.point y) ↔ y ∈ StrictLimitPoints A := by
  have h := (Jensen.Square.acc_iff (C := subset A) (ordinals.point_lt.mpr lt)).symm.trans
    ordinals.acc_iff
  rw [row_subset] at h
  exact h.trans (and_iff_right lt)

theorem trace_point_iff (y : θ.ToType) (A B : Set θ.ToType) :
    (∀ z, V.mem z (subset B) ↔ V.mem z (subset A) ∧ V.mem z (ordinals.point y)) ↔
      B = A ∩ Iio y := by
  have h := ordinals.trace_iff (inOrdinal A) (inOrdinal B) y
  rw [row_subset,row_subset] at h
  exact h

theorem shortOrdinal_iff {α : Ordinal.{u}} (lim : x ∈ StrictLimitPoints univ) (A : Set θ.ToType) :
    ShortClub (pairs zf) (ordinals.val α) (ordinals.point x) (subset A) ↔
      ClubBelow A x ∧ typeLT A ≤ α := by
  have c := Jensen.Square.club_iff.symm.trans (ordinals.club_iff (inOrdinal A) x lim)
  have r := (short_iff_rank zf (ordinals.ordinal α) (ordinals.ordinal θ)
    (inOrdinal A)).symm.trans (ordinals.short_iff (inOrdinal A) α)
  rw [row_subset] at c r
  refine and_congr c (Iff.trans ?_ r)
  constructor <;> rintro ⟨τ,r,h,k⟩ <;> exact ⟨τ,r,k,h⟩

theorem shortClub_iff (lim : x ∈ StrictLimitPoints univ) (A : Set θ.ToType) :
    ShortClub (pairs zf) (ordinals.val χ.ord) (ordinals.point x) (subset A) ↔
      ClubBelow A x ∧ typeLT A ≤ χ.ord :=
  shortOrdinal_iff lim A

theorem read_shortClub {A : V.{u}.Domain} (lim : x ∈ StrictLimitPoints univ)
    (club : ShortClub (pairs zf) (ordinals.val χ.ord) (ordinals.point x) A) :
    ∃ B : Set θ.ToType, A = subset B ∧ ClubBelow B x ∧ typeLT B ≤ χ.ord := by
  have sub := fun z hz => ordinals.transitive θ _ (ordinals.point_mem x) z (club.1.1.1 z hz)
  have e := subset_row sub
  exact ⟨ordinals.row θ A,e.symm,(shortClub_iff lim _).mp (e.symm ▸ club)⟩

theorem listRowOrdinal_iff {α : Ordinal.{u}} {P : V.{u}.Domain} (lim : x ∈ StrictLimitPoints univ) :
    ListRow (pairs zf) (ordinals.val α) (ordinals.point x) P ↔
      ∃ F : Set (Set θ.ToType), P = family F ∧ #F ≤ #(α.ToType) ∧
        ∀ B ∈ F, ClubBelow B x ∧ typeLT B ≤ α := by
  constructor
  · rintro ⟨size,rows⟩
    let F := {B : Set θ.ToType | V.mem (subset B) P}
    have e : family F = P := family_read (fun b hb z hz =>
      ordinals.transitive θ _ (ordinals.point_mem x) z ((rows b hb).1.1.1 z hz))
    exact ⟨F,e.symm,((familyPresentation F).le_iff (Presents.ordinal α)).mp (e.symm ▸ size),
      fun B hB => (shortOrdinal_iff lim B).mp (rows _ hB)⟩
  · rintro ⟨F,rfl,size,rows⟩
    refine ⟨((familyPresentation F).le_iff (Presents.ordinal α)).mpr size,fun b hb => ?_⟩
    obtain ⟨B,hB,rfl⟩ := (mem_family F b).mp hb
    exact (shortOrdinal_iff lim B).mpr (rows B hB)

theorem listRow_iff {P : V.{u}.Domain} (lim : x ∈ StrictLimitPoints univ) :
    ListRow (pairs zf) (ordinals.val χ.ord) (ordinals.point x) P ↔
      ∃ F : Set (Set θ.ToType), P = family F ∧ #F ≤ χ ∧
        ∀ B ∈ F, ClubBelow B x ∧ typeLT B ≤ χ.ord := by
  rw [listRowOrdinal_iff lim,mk_ord_toType]

end InfinitaryCombinatorics.DoddJensen.Guessing
