import InfinitaryCombinatorics.MAD.BlockRange
import InfinitaryCombinatorics.MAD.BlockOverlap
import InfinitaryCombinatorics.MAD.ModuloSupport

/-!
# Separating a maximal family modulo bounded width

A Katětov reduction to a proper bounded-width ideal gives a positive
set on which all the sets in the source ideal have bounded width.
This rules out a reduction of a maximal extension, even to an ideal
based on a different sequence of finite blocks.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {C D : ℕ → Set ℕ} {A : Set (Set ℕ)} {J : SetIdeal ℕ} {f : ℕ → ℕ}

theorem small_image_blocks {S : Set ℕ}
    (hs : (blockWidth D).Small (· ∈ (f ⁻¹' S : Set ℕ))) :
    (blockWidth (fun i => f '' D i)).Small (· ∈ S) := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,fun i => ?_⟩
  have sub : S ∩ f '' D i ⊆ f '' ((f ⁻¹' S) ∩ D i) := by
    rintro _ ⟨m,x,h,rfl⟩
    exact ⟨x,⟨m,h⟩,rfl⟩
  exact (encard_le_encard sub).trans ((encard_image_le _ _).trans (hk i))

theorem blockWidth_positive_restriction_of_katetov
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hd : ∀ n, (D n).Finite) (hp : (blockWidth D).IsProper)
    (le : PcfProject.Ideal.Le (blockWidth C) J)
    (red : Katetov J (blockWidth D)) :
    ∃ Y : Set ℕ, Positive (blockWidth C) Y ∧
      ∀ S : Set ℕ, J.Small (· ∈ S) → (blockWidth C).Small (· ∈ (Y ∩ S : Set ℕ)) := by
  obtain ⟨g,hg⟩ := red
  have map : KatetovMap (blockWidth C) (blockWidth D) g := fun S m => hg S (le _ m)
  have image := blockWidth_range_proper hc hl hd hp map
  have incl : PcfProject.Ideal.Le (blockWidth C) (blockWidth (fun i => g '' D i)) :=
    fun p m => small_image_blocks (map {i | p i} m)
  obtain ⟨Y,pos,trace⟩ := blockWidth_common_trace hc hl
    (fun i => (hd i).image g) image incl
  refine ⟨Y,pos,fun S m => ?_⟩
  obtain ⟨k,hk⟩ := small_image_blocks (hg S m)
  refine ⟨k,fun n => ?_⟩
  obtain ⟨i,sub⟩ := trace n
  have inc : Y ∩ S ∩ C n ⊆ S ∩ g '' D i := fun _ t => ⟨t.1.2,sub ⟨t.1.1,t.2⟩⟩
  exact (encard_le_encard inc).trans (hk i)

theorem MaximalMod.not_katetov_blockWidth (ha : MaximalMod (blockWidth C) A)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hd : ∀ n, (D n).Finite) (hp : (blockWidth D).IsProper) :
    ¬ Katetov (generatedMod (blockWidth C) A) (blockWidth D) := by
  intro red
  obtain ⟨Y,pos,thin⟩ := blockWidth_positive_restriction_of_katetov hc hl hd hp
    (le_generatedMod _ _) red
  obtain ⟨a,mem,hit⟩ := ha.2 Y pos
  exact hit (thin a (generatedMod_mem _ mem))

end InfinitaryCombinatorics.MADTheory
