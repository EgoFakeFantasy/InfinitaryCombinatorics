import CountableBounds

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

section Transport

variable {N : Structure.{u}} (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y)

include inj full

theorem subset_iff {Y w} : N.MemberSubset (j Y) (j w) ↔ M.MemberSubset Y w := by
  constructor
  · intro sub x hx
    exact (image_member_l j inj full).mp (sub _ ((image_member_l j inj full).mpr hx))
  · intro sub y hy
    obtain ⟨x, hx, rfl⟩ := (full Y y).mp hy
    exact (image_member_l j inj full).mpr (sub x hx)

/-- There are no extra natural numbers below the image of the old ω. -/
theorem infinite_iff {Y w} :
    InfiniteReal_d N (j w) (j Y) ↔ InfiniteReal_d M w Y := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  constructor
  · intro h
    refine ⟨(subset_iff j inj full).mp h.1, fun i hi => ?_⟩
    obtain_dep ⟨y, hy, iy⟩ := h.2 _ (mem.mpr hi)
    obtain ⟨x, hx, rfl⟩ := (full Y y).mp hy
    exact ⟨x, hx, mem.mp iy⟩
  · intro h
    refine ⟨(subset_iff j inj full).mpr h.1, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (full w a).mp ha
    obtain_dep ⟨x, hx, ix⟩ := h.2 i hi
    exact ⟨j x, mem.mpr hx, mem.mpr ix⟩

theorem split_iff {w Y X} :
    Split_d N (j w) (j Y) (j X) ↔ Split_d M w Y X := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  constructor
  · intro split i hi
    obtain_dep ⟨⟨a, ha, ia, ax⟩, b, hb, ib, bx⟩ := split _ (mem.mpr hi)
    obtain ⟨s, hs, rfl⟩ := (full Y a).mp ha
    obtain ⟨t, ht, rfl⟩ := (full Y b).mp hb
    exact ⟨⟨s, hs, mem.mp ia, mem.mp ax⟩, t, ht, mem.mp ib, fun h => bx (mem.mpr h)⟩
  · intro split a ha
    obtain ⟨i, hi, rfl⟩ := (full w a).mp ha
    obtain_dep ⟨⟨s, hs, is', sx⟩, t, ht, it, tx⟩ := split i hi
    exact ⟨⟨j s, mem.mpr hs, mem.mpr is', mem.mpr sx⟩, j t, mem.mpr ht,
      mem.mpr it, fun h => tx (mem.mp h)⟩

end Transport

/-- One test real X at a time. The sources S and R can be different.
The second clause ranges over all X, even finite ones. -/
def Answered (N : Structure.{u}) (w S R X : N.Domain) : Prop :=
  (InfiniteReal_d N w X → ∃ a, N.mem a S ∧ Split_d N w X a) ∧
  ∃ b, N.mem b R ∧ ¬ Split_d N w b X

theorem answered_iff {N : Structure.{u}} (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y) {w S R X} :
    Answered N (j w) (j S) (j R) (j X) ↔ Answered M w S R X := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  constructor
  · rintro ⟨split, b, hb, no⟩
    obtain ⟨t, ht, rfl⟩ := (full R b).mp hb
    refine ⟨fun big => ?_, t, ht, fun h => no ((split_iff j inj full).mpr h)⟩
    obtain_dep ⟨a, ha, yes⟩ := split ((infinite_iff j inj full).mpr big)
    obtain ⟨s, hs, rfl⟩ := (full S a).mp ha
    exact ⟨s, hs, (split_iff j inj full).mp yes⟩
  · rintro ⟨split, b, hb, no⟩
    refine ⟨fun big => ?_, j b, mem.mpr hb, fun h => no ((split_iff j inj full).mp h)⟩
    obtain_dep ⟨a, ha, yes⟩ := split ((infinite_iff j inj full).mp big)
    exact ⟨j a, mem.mpr ha, (split_iff j inj full).mpr yes⟩

def Survive (N : Structure.{u}) (w S R : N.Domain) : Prop :=
  SplittingFamily N w S ∧ ReapingFamily N w R

theorem survive_iff {w S R} : Survive M w S R ↔
    (∀ a, M.mem a S → M.MemberSubset a w) ∧
    (∀ b, M.mem b R → InfiniteReal_d M w b) ∧
    ∀ X, M.MemberSubset X w → Answered M w S R X := by
  constructor
  · rintro ⟨⟨sub, split⟩, big, reap⟩
    exact ⟨sub, big, fun X h => ⟨fun hx => split X h hx.2, reap X h⟩⟩
  · rintro ⟨sub, big, answers⟩
    exact ⟨⟨sub, fun X h hx => (answers X h).1 ⟨h, hx⟩⟩, big, fun X h => (answers X h).2⟩

/-- Any counterexample in an intermediate model persists in every later model. -/
theorem reflect_survival {N : Structure.{u}} (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y) {w S R}
    (h : Survive N (j w) (j S) (j R)) : Survive M w S R := by
  obtain ⟨s, r, test⟩ := survive_iff.mp h
  exact survive_iff.mpr ⟨fun a ha => (subset_iff j inj full).mp
    (s _ ((image_member_l j inj full).mpr ha)),
    fun b hb => (infinite_iff j inj full).mp (r _ ((image_member_l j inj full).mpr hb)),
    fun X hx => (answered_iff j inj full).mp (test _ ((subset_iff j inj full).mpr hx))⟩

end InfinitaryCombinatorics.CountableSupport
