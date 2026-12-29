import InfinitaryCombinatorics.MAD.CalibreSupport
import InfinitaryCombinatorics.MAD.ModuloBlocks
import InfinitaryCombinatorics.MAD.ModuloPPlus
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Calibre after adjoining generators to a P-ideal

A union of fewer than κ P-ideals has calibre (κ, ω) modulo finite sets.
For an almost disjoint extension of a P-ideal, the converse bound on
the number of generators follows by applying the support theorem to
the identity. At countable calibre one recovers the P-ideal condition.
-/

namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal

namespace SetIdeal

variable {Y : Type} {K : SetIdeal Y} {κ : Cardinal.{0}}

theorem PIdeal.modFinCalibre (hp : PIdeal K) (inf : ℵ₀ ≤ κ) :
    ModFinCalibre K κ := by
  intro I size s hs
  have : Infinite I := aleph0_le_mk_iff.mp (inf.trans size)
  let e := _root_.Infinite.natEmbedding I
  obtain ⟨b,hb,sub⟩ := hp (fun n => s (e n)) (fun n => hs (e n))
  refine ⟨b,hb,(infinite_range_of_injective e.injective).mono ?_⟩
  rintro _ ⟨n,rfl⟩
  exact sub n

theorem modFinCalibre_aleph0_iff : ModFinCalibre K ℵ₀ ↔ PIdeal K := by
  refine ⟨fun h s hs => ?_,fun hp => hp.modFinCalibre le_rfl⟩
  let t (n : ℕ) := {y | ∃ j ∈ Finset.range (n+1), y ∈ s j}
  have small (n : ℕ) : K.Small (· ∈ t n) :=
    (K.finset_small_iff (Finset.range (n+1)) (fun j y => y ∈ s j)).mpr fun j _ => hs j
  obtain ⟨b,hb,many⟩ := h mk_nat.ge t small
  refine ⟨b,hb,fun j => ?_⟩
  obtain ⟨n,sub,lt⟩ := many.exists_gt j
  exact (almostSubset_of_subset
    (show s j ⊆ t n from fun _ m => ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_lt lt),m⟩)).trans sub

/-- For each small input choose one covering P-ideal. An infinite fiber
of the choice map suffices, even if κ is singular. -/
theorem modFinCalibre_of_cover {T : Type} (inf : ℵ₀ ≤ κ) (size : #T < κ)
    (P : T → SetIdeal Y) (hp : ∀ t, PIdeal (P t))
    (cover : ∀ s : Set Y, K.Small (· ∈ s) ↔ ∃ t, (P t).Small (· ∈ s)) :
    ModFinCalibre K κ := by
  intro I hi s hs
  have : Infinite I := aleph0_le_mk_iff.mp (inf.trans hi)
  choose k hk using fun i => (cover (s i)).mp (hs i)
  obtain ⟨t,many⟩ := Cardinal.exists_infinite_fiber k (size.trans_le hi)
  have : Infinite (k ⁻¹' {t}) := many
  let e := _root_.Infinite.natEmbedding (k ⁻¹' {t})
  have small (n : ℕ) : (P t).Small (· ∈ s (e n).val) := by
    have eq : k (e n).val = t := (e n).property
    have atIndex := hk (e n).val
    rwa [eq] at atIndex
  obtain ⟨b,hb,sub⟩ := hp t (fun n => s (e n).val) small
  have inj : Function.Injective (fun n => (e n).val) := Subtype.val_injective.comp e.injective
  refine ⟨b,(cover b).mpr ⟨t,hb⟩,(infinite_range_of_injective inj).mono ?_⟩
  rintro _ ⟨n,rfl⟩
  exact sub n

end SetIdeal

namespace MADTheory

variable {X : Type} {J : SetIdeal X} {A : Set (Set X)} {κ : Cardinal.{0}}

/-- A finite subfamily is coded by a finset of actual members of A. -/
private def part (t : Finset A) : Set (Set X) := Subtype.val '' (t : Set A)

private theorem small_iff_part (J : SetIdeal X) (A : Set (Set X)) (s : Set X) :
    (generatedMod J A).Small (· ∈ s) ↔
      ∃ t : Finset A, J.Small (· ∈ (s \ ⋃₀ part t : Set X)) := by
  constructor
  · rintro ⟨p,hp,t,ht⟩
    refine ⟨t,J.subset_small hp ?_⟩
    intro x hx
    rcases ht x hx.1 with h|⟨a,ha,mem⟩
    · exact h
    exact (hx.2 ⟨a.val,⟨a,ha,rfl⟩,mem⟩).elim
  rintro ⟨t,h⟩
  refine (generatedMod_small J A s).mpr ⟨part t,t.finite_toSet.image _,?_,h⟩
  rintro _ ⟨a,_,rfl⟩
  exact a.property

theorem modFinCalibre_generatedMod_of_lt (hp : PIdeal J) (inf : ℵ₀ ≤ κ) (size : #A < κ) :
    ModFinCalibre (generatedMod J A) κ := by
  have bound : #(Finset A) < κ := by
    rcases A.finite_or_infinite with fin|large
    · let _ := fin.fintype
      exact (mk_lt_aleph0 _).trans_le inf
    let _ := large.to_subtype
    rwa [mk_finset_of_infinite]
  intro I hi u hu
  refine modFinCalibre_of_cover (K := generatedMod J A) inf bound
    (fun t => generatedMod J (part t))
    (fun t => pIdeal_generatedMod_of_finite hp (t.finite_toSet.image _)) ?_ hi u hu
  intro s
  constructor
  · intro h
    obtain ⟨t,small⟩ := (small_iff_part J A s).mp h
    exact ⟨t,(generatedMod_small J (part t) s).mpr
      ⟨part t,t.finite_toSet.image _,Subset.rfl,small⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨F,fin,sub,small⟩ := (generatedMod_small J (part t) s).mp h
  refine (generatedMod_small J A s).mpr ⟨F,fin,sub.trans ?_,small⟩
  rintro _ ⟨a,_,rfl⟩
  exact a.property

/-- Countably many generators preserve an Fσ presentation. -/
theorem fsigma_generatedMod_of_countable {I : SetIdeal ℕ} {B : Set (Set ℕ)}
    (hf : FSigma I) (hc : B.Countable) : FSigma (generatedMod I B) := by
  let _ := hc.to_subtype
  choose C closed cov using fun t : Finset B =>
    small_trace_isFσ hf (show Continuous (fun d : ℕ → Bool => d) from continuous_id) (⋃₀ part t)ᶜ
  obtain ⟨q,hq⟩ := exists_surjective_nat (Finset B × ℕ)
  refine ⟨fun n => C (q n).1 (q n).2,fun n => closed _ _,?_⟩
  ext d
  change (generatedMod I B).Small (· ∈ {n | d n = true}) ↔ _
  rw [small_iff_part,mem_iUnion]
  constructor
  · rintro ⟨t,small⟩
    have mem : d ∈ ⋃ n, C t n := by rw [← cov]; exact small
    obtain ⟨n,hn⟩ := mem_iUnion.mp mem
    obtain ⟨k,hk⟩ := hq (t,n)
    exact ⟨k,by rw [hk]; exact hn⟩
  rintro ⟨k,mem⟩
  have h : d ∈ ⋃ n, C (q k).1 n := mem_iUnion.mpr ⟨(q k).2,mem⟩
  rw [← cov] at h
  exact ⟨(q k).1,h⟩

section Naturals

variable {I : SetIdeal ℕ} {B : Set (Set ℕ)}

/-- The identity witnesses every generator, and no finite error can
witness even one when the base is admissible. -/
theorem ADMod.lt_of_modFinCalibre (ha : ADMod I B) (hj : Admissible I)
    (cal : ModFinCalibre (generatedMod I B) κ) : #B < κ := by
  have size := ha.pullbackSupport_sdiff_lt_of_calibre cal (g := id) (fun _ h => h)
  rw [finitePullbackSupport_eq_empty hj (g := id) (fun _ h => h),sdiff_empty] at size
  refine (mk_le_mk_of_subset ?_).trans_lt size
  intro b hb
  refine mem_pullbackSupport_iff.mpr ⟨b,generatedMod_mem I hb,hb,?_⟩
  change Positive I (b ∩ b)
  rw [inter_self]
  exact ha.1 b hb

theorem ADMod.modFinCalibre_generatedMod_iff (ha : ADMod I B) (hj : Admissible I)
    (hp : PIdeal I) (inf : ℵ₀ ≤ κ) :
    ModFinCalibre (generatedMod I B) κ ↔ #B < κ :=
  ⟨ha.lt_of_modFinCalibre hj,modFinCalibre_generatedMod_of_lt hp inf⟩

/-- Every admissible Fσ P-ideal admits a proper Fσ extension of calibre
(ω₁, ω) which fails the P-ideal condition. -/
theorem exists_calibre_non_pIdeal_extension (hf : FSigma I) (hj : Admissible I)
    (hp : PIdeal I) :
    ∃ B : Set (Set ℕ), B.Countable ∧ B.Infinite ∧ ADMod I B ∧
      Admissible (generatedMod I B) ∧ FSigma (generatedMod I B) ∧
      ModFinCalibre (generatedMod I B) ℵ₁ ∧ ¬ PIdeal (generatedMod I B) := by
  obtain ⟨A,count,inf,ad⟩ := exists_countable_infinite_adMod_of_fsigma hf hj
  exact ⟨A,count,inf,ad,generatedMod_admissible hj (ad.generatedMod_proper inf),
    fsigma_generatedMod_of_countable hf count,
    (ad.modFinCalibre_generatedMod_iff hj hp aleph0_lt_aleph_one.le).mpr
      (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr count)),
    ad.not_pIdeal_generatedMod hj inf⟩

end Naturals
end MADTheory
end InfinitaryCombinatorics
