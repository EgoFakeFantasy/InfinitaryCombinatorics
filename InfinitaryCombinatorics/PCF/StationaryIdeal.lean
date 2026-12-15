/- Adapted from EgoFakeFantasy/PCFAlephOmega4 (1425aaf), Apache-2.0.
   Local module paths; see docs/PCF.md. -/
import InfinitaryCombinatorics.Filters.Extension
import InfinitaryCombinatorics.PCF.Stationary

/-!
# The nonstationary ideal

This module connects the project's verified stationary-set API to the ideal
and eventual-truth API used by reduced products.  It is the basic ideal in
Shelah's Theorem 24.16.  No true-cofinality assertion is made here.
-/

namespace PcfProject

universe u v

open Set Cardinal
open scoped Cardinal

def nonstationaryIdeal
    (alpha : Type u)
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0) : Ideal alpha where
  Small S := Nonstationary {i | S i}
  empty_small := nonstationary_empty
  subset_small := by
    intro A B hA hBA
    exact nonstationary_mono (fun i hi => hBA i hi) hA
  union_small := by
    intro A B hA hB
    exact nonstationary_union hCof hA hB

@[simp] theorem nonstationaryIdeal_small_iff
    {alpha : Type u}
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0)
    (S : alpha -> Prop) :
    (nonstationaryIdeal alpha hCof).Small S ↔
      Nonstationary {i | S i} :=
  Iff.rfl

theorem nonstationaryIdeal_isProper
    {alpha : Type u}
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    [Nonempty alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0) :
    (nonstationaryIdeal alpha hCof).IsProper := by
  intro hSmall
  have hNonstationary : Nonstationary (Set.univ : Set alpha) := by
    simpa only [Set.setOf_true] using (nonstationaryIdeal_small_iff hCof _).mp hSmall
  exact (nonstationary_iff_not_stationary Set.univ).mp hNonstationary
    (univ_stationary hCof)

theorem nonstationaryIdeal_eventually_iff_contains_club
    {alpha : Type u}
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0)
    (P : alpha -> Prop) :
    (nonstationaryIdeal alpha hCof).Eventually P ↔
      exists C : Set alpha, IsClub C /\ forall i, i ∈ C -> P i := by
  constructor
  · rintro ⟨C, hC, hAvoid⟩
    refine ⟨C, hC, ?_⟩
    intro i hiC
    by_contra hi
    exact hAvoid i hiC hi
  · rintro ⟨C, hC, hCP⟩
    exact ⟨C, hC, fun i hiC hiNot => hiNot (hCP i hiC)⟩

theorem nonstationaryIdeal_le_iff_eventually_of_isClub
    {alpha : Type u}
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0)
    (J : Ideal alpha) :
    Ideal.Le (nonstationaryIdeal alpha hCof) J ↔
      forall C : Set alpha, IsClub C ->
        J.Eventually (fun i => i ∈ C) := by
  constructor
  · intro hLe C hC
    apply hLe
    exact ⟨C, hC, fun i hiC hiNotC => hiNotC hiC⟩
  · intro hClubs S hS
    obtain ⟨C, hC, hAvoid⟩ := hS
    exact J.subset_small (hClubs C hC) (by
      intro i hiS hiC
      exact hAvoid i hiC hiS)

/-! Restricting an ideal which contains every target club along a normal
cofinal map produces an ideal containing the source nonstationary ideal.
The image-of-club theorem supplies target clubs, and injectivity of a normal
map turns eventual image membership back into eventual source membership. -/
theorem nonstationaryIdeal_le_restrictAlong_of_isNormal_of_isCofinal
    {alpha : Type u} {beta : Type v}
    [LinearOrder alpha] [WellFoundedLT alpha] [Nonempty alpha]
    [LinearOrder beta]
    (hAlphaCof : Order.cof alpha ≠ Cardinal.aleph0)
    (J : Ideal beta)
    (hClubs : forall C : Set beta, IsClub C ->
      J.Eventually (fun b => b ∈ C))
    (f : alpha -> beta)
    (hf : Order.IsNormal f)
    (hCof : IsCofinal (Set.range f)) :
    Ideal.Le (nonstationaryIdeal alpha hAlphaCof)
      (J.restrictAlong f) := by
  apply (nonstationaryIdeal_le_iff_eventually_of_isClub
    hAlphaCof (J.restrictAlong f)).mpr
  intro C hC
  have hImageClub : IsClub (f '' C) :=
    isClub_image_of_isNormal_of_isCofinal hf hCof hC
  have hImage : J.Eventually
      (fun b => exists a, f a = b /\ a ∈ C) :=
    J.eventually_mono (hClubs (f '' C) hImageClub) (by
      intro b hb
      obtain ⟨a, haC, hab⟩ := hb
      exact ⟨a, hab, haC⟩)
  exact J.restrictAlong_eventually_of_eventually_image
    f hf.strictMono.injective (fun a => a ∈ C) hImage

theorem exists_club_subset_of_forall_nonstationaryIdeal_extension_eventually
    {alpha : Type u}
    [LinearOrder alpha]
    [WellFoundedLT alpha]
    (hCof : Order.cof alpha ≠ Cardinal.aleph0)
    (P : alpha -> Prop)
    (hAll : forall J : Ideal alpha,
      J.IsUltrafilterDual ->
      Ideal.Le (nonstationaryIdeal alpha hCof) J ->
      J.Eventually P) :
    exists C : Set alpha,
      IsClub C /\ forall i, i ∈ C -> P i := by
  apply
    (nonstationaryIdeal_eventually_iff_contains_club hCof P).mp
  exact
    (Ideal.eventually_iff_forall_ultrafilterDual_extension
      (nonstationaryIdeal alpha hCof) P).mpr hAll

end PcfProject
