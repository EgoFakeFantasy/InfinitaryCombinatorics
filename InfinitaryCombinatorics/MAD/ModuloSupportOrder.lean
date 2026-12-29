import InfinitaryCombinatorics.MAD.ModuloSupport
import InfinitaryCombinatorics.Filters.Blass
import Mathlib.Data.Set.Finite.Range

/-!
# Maximality, supports and reductions of generated ideals

Maximality extends the support criterion to arbitrary sets. Under a
Rudin–Keisler witness, inverse images preserve almost disjointness and
the exact supports of pulled-back sets. This conclusion concerns the
traces of inverse images only.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal
universe u v
variable {X : Type u} {J : SetIdeal X} {A : Set (Set X)}

/-- A positive remainder would have a positive trace on a member of the
family, which would then have to lie in the proposed cover. -/
theorem MaximalMod.generatedMod_small_iff (h : MaximalMod J A) (s : Set X) :
    (generatedMod J A).Small (· ∈ s) ↔ (supportMod J A s).Finite := by
  refine ⟨h.1.supportMod_finite,fun hf => (generatedMod_small J A s).mpr
    ⟨supportMod J A s,hf,fun _ e => e.1,?_⟩⟩
  by_contra hp
  obtain ⟨a,ha,hit⟩ := h.2 (s \ ⋃₀ supportMod J A s) hp
  have hm : a ∈ supportMod J A s :=
    ⟨ha,fun hs => hit (J.subset_small hs fun _ e => ⟨e.1.1,e.2⟩)⟩
  exact hit (J.subset_small J.empty_small fun _ e => e.1.2 ⟨a,hm,e.2⟩)

theorem ADMod.maximalMod_iff_supportMod_finite (ha : ADMod J A) :
    MaximalMod J A ↔ ∀ s : Set X,
      (generatedMod J A).Small (· ∈ s) ↔ (supportMod J A s).Finite := by
  refine ⟨fun h => h.generatedMod_small_iff,fun h => ⟨ha,fun s hs => ?_⟩⟩
  by_contra miss
  have he : supportMod J A s = ∅ := eq_empty_of_forall_notMem
    fun a hm => miss ⟨a,hm.1,hm.2⟩
  have small := ha.supportMod_covers ((h s).mpr (by rw [he]; exact finite_empty))
  exact hs (by simpa [he] using small)

section Pullback
variable {Y : Type v} {K : SetIdeal Y} {f : Y → X}

theorem ADMod.preimage (ha : ADMod J A) (hf : K.pushforward f = J) :
    ADMod K (Set.preimage f '' A) := by
  subst J
  constructor
  · rintro _ ⟨a,hm,rfl⟩
    exact ha.1 _ hm
  · rintro _ ⟨a,hm,rfl⟩ _ ⟨b,hn,rfl⟩ ne
    exact ha.2 _ hm _ hn (fun e => ne (congrArg (Set.preimage f) e))

theorem ADMod.preimage_injOn (ha : ADMod J A) (hf : K.pushforward f = J) :
    InjOn (Set.preimage f) A := by
  subst J
  intro a ham b hbm he
  by_contra ne
  have h : K.Small (· ∈ ((f ⁻¹' a) ∩ (f ⁻¹' b) : Set Y)) := ha.2 _ ham _ hbm ne
  rw [he,inter_self] at h
  exact ha.1 _ hbm h

theorem ADMod.preimage_card_lift (ha : ADMod J A) (hf : K.pushforward f = J) :
    Cardinal.lift.{u} #(Set.preimage f '' A) = Cardinal.lift.{v} #A :=
  mk_image_eq_of_injOn_lift _ _ (ha.preimage_injOn hf)

theorem supportMod_preimage (hf : K.pushforward f = J) (A : Set (Set X)) (s : Set X) :
    supportMod K (Set.preimage f '' A) (f ⁻¹' s) = Set.preimage f '' supportMod J A s := by
  subst J
  ext t
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hp⟩
    exact ⟨a,⟨ha,hp⟩,rfl⟩
  · rintro ⟨a,⟨ha,hp⟩,rfl⟩
    exact ⟨mem_image_of_mem _ ha,hp⟩

/-- Taking the generated ideal commutes with the given pushforward.
The finite-cover calculation works for any family of generators. -/
theorem generatedMod_pushforward (hf : K.pushforward f = J) (A : Set (Set X)) :
    (generatedMod K (Set.preimage f '' A)).pushforward f = generatedMod J A := by
  subst J
  apply PcfProject.Ideal.ext
  intro p
  let s := {x | p x}
  have pull (F : Set (Set X)) :
      K.Small (· ∈ ((f ⁻¹' s) \ ⋃₀ (Set.preimage f '' F) : Set Y)) ↔
        (K.pushforward f).Small (· ∈ (s \ ⋃₀ F : Set X)) := by
    change K.Small (· ∈ ((f ⁻¹' s) \ ⋃₀ (Set.preimage f '' F) : Set Y)) ↔
      K.Small (· ∈ (f ⁻¹' (s \ ⋃₀ F) : Set Y))
    rw [sUnion_image,preimage_sdiff,preimage_sUnion]
  change (generatedMod K (Set.preimage f '' A)).Small (· ∈ (f ⁻¹' s : Set Y)) ↔
    (generatedMod (K.pushforward f) A).Small (· ∈ s)
  rw [generatedMod_small,generatedMod_small]
  constructor
  · rintro ⟨G,hg,hGA,hr⟩
    obtain ⟨F,hFA,hfin,rfl⟩ := hg.exists_subset_finite_image_eq hGA
    exact ⟨F,hfin,hFA,(pull F).mp hr⟩
  · rintro ⟨F,hfin,hFA,hr⟩
    exact ⟨Set.preimage f '' F,hfin.image _,image_mono hFA,(pull F).mpr hr⟩

end Pullback

variable {Y : Type u} {K : SetIdeal Y} {f : Y → X}

theorem ADMod.preimage_card (ha : ADMod J A) (hf : K.pushforward f = J) :
    #(Set.preimage f '' A) = #A :=
  mk_image_eq_of_injOn _ _ (ha.preimage_injOn hf)

theorem generatedMod_rk (hf : K.pushforward f = J) (A : Set (Set X)) :
    RudinKeisler (generatedMod J A) (generatedMod K (Set.preimage f '' A)) :=
  ⟨f,generatedMod_pushforward hf A⟩

theorem generatedMod_katetov (hf : K.pushforward f = J) (A : Set (Set X)) :
    Katetov (generatedMod J A) (generatedMod K (Set.preimage f '' A)) :=
  (generatedMod_rk hf A).katetov

theorem generatedMod_rb (hf : K.pushforward f = J) (hfin : FiniteToOne f) (A : Set (Set X)) :
    RudinBlass (generatedMod J A) (generatedMod K (Set.preimage f '' A)) :=
  ⟨f,hfin,generatedMod_pushforward hf A⟩

end InfinitaryCombinatorics.MADTheory
