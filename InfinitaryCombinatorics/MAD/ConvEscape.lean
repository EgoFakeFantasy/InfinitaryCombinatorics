import InfinitaryCombinatorics.MAD.ConvRows

/-!
# Escaping reductions to conv in ZFC

Brendle, Guzmán, Hrušák and Raghavan, arXiv:2206.14936, Definition 41,
Lemma 42 and Corollary 43. The source of a Katětov map is the rational
unit interval. The target family can start from any prescribed infinite AD
seed of size below the continuum. No regularity of the continuum is needed.
-/

namespace InfinitaryCombinatorics.MADTheory.Conv
open Set Cardinal SetIdeal

variable {A : Set (Set ℕ)}

/-- A simultaneous positive escape for fewer than continuum many old small
sets, even if they do not form an almost disjoint family. -/
theorem simultaneous {ι : Type} (hι : #ι < 𝔠) (S : ι → Set Point)
    (hS : ∀ i, ideal.Small (· ∈ S i)) :
    ∃ D : Set Point, Positive ideal D ∧ ∀ i, (D ∩ S i).Finite := by
  classical
  choose K hk hs using fun i => sparse_of_small (hS i)
  have hlt : #(⋃ i, K i) < 𝔠 := by
    refine mk_iUnion_le_sum_mk.trans_lt ((sum_le_sum _ (fun _ : ι => ℵ₀) ?_).trans_lt ?_)
    · exact fun i => le_aleph0_iff_set_countable.mpr (hk i).countable
    · exact (sum_const' _ _).trans_lt (mul_lt_of_lt aleph0_lt_continuum.le hι aleph0_lt_continuum)
  obtain ⟨D,hp,hd⟩ := escape_points hlt
  exact ⟨D,hp,fun i => hd _ (fun x hn =>
    hs i x (fun h => hn (mem_iUnion_of_mem i h)))⟩

theorem admissible : Admissible ideal := by
  obtain ⟨D,hp,_⟩ := escape_points (F := ∅) (by
    rw [mk_eq_zero]; exact aleph0_pos.trans aleph0_lt_continuum)
  exact ⟨fun h => hp (ideal.subset_small h (fun _ _ => trivial)),
    fun p => inIdeal_of_finite _ (finite_singleton p)⟩

/-- Lemma 42. The actual escaping member is infinite; in particular this
also works when the reduction is not finite-to-one. -/
theorem break_map (hc : #A < 𝔠) {f : Point → ℕ}
    (hf : KatetovMap (generatedIdeal A) ideal f) :
    ∃ B ∈ Orthogonal A, B.Infinite ∧ Positive ideal (f ⁻¹' B) := by
  obtain ⟨D,hp,hh⟩ := simultaneous hc (fun a : A => f ⁻¹' a.val)
    (fun a => hf _ (inIdeal_of_mem a.property))
  have hb : Positive ideal (f ⁻¹' (f '' D)) :=
    fun hn => hp (ideal.subset_small hn (fun _ h => mem_image_of_mem _ h))
  refine ⟨f '' D,?_,fun h => hb (hf _ (inIdeal_of_finite _ h)),hb⟩
  intro a ha
  refine ((hh ⟨a,ha⟩).image f).subset ?_
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,h⟩,rfl⟩

/-- A map from all rational points into an infinite orthogonal set would
be a reduction, since an injection has finite pullbacks of finite sets. -/
theorem mad_of_no_reduction (ha : R0.AlmostDisjoint A)
    (hn : ¬ Katetov (generatedIdeal A) ideal) : MAD A := by
  classical
  refine ⟨ha,fun Y hy => ?_⟩
  by_contra! h
  obtain ⟨g⟩ : Nonempty (Point ↪ ℕ) := (mk_le_aleph0_iff.mpr
    (inferInstance : Countable Point)).trans_eq mk_nat.symm
  let e := g.trans (hy.natEmbedding Y)
  let f (x : Point) := (e x).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  apply hn
  refine ⟨f,?_⟩
  intro s hs
  have hf : (Y ∩ s).Finite := orthogonal_generated_iff.mpr (show Y ∈ Orthogonal A
    from fun a ha' => h a ha') _ hs
  exact inIdeal_of_finite _ ((hf.preimage hi.injOn).subset (fun p hp => ⟨(e p).property,hp⟩))

theorem extension (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ M : Set (Set ℕ), A ⊆ M ∧ MAD M ∧ ¬ Katetov (generatedIdeal M) ideal := by
  classical
  let P (f : Point → ℕ) (B : Set (Set ℕ)) := ¬ KatetovMap (generatedIdeal B) ideal f
  have ht : #(Point → ℕ) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,mk_nat]
    exact (power_le_power_left aleph0_ne_zero (mk_le_aleph0_iff.mpr
      (inferInstance : Countable Point))).trans_eq aleph0_power_aleph0
  have hs (f : Point → ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (hc' : #B < 𝔠) :
      ∃ b, ADFamily (insert b B) ∧ ∀ M, insert b B ⊆ M → P f M := by
    by_cases hf : KatetovMap (generatedIdeal B) ideal f
    · obtain ⟨b,ho,hi,hp⟩ := break_map hc' hf
      exact ⟨b,ad_insert_orthogonal hb.2 hi ho,
        fun _ h g => hp (g _ (inIdeal_of_mem (h (mem_insert _ _))))⟩
    obtain ⟨b,hb'⟩ := hb.1.nonempty
    exact ⟨b,by simpa [insert_eq_of_mem hb'] using! hb.2,
      fun _ h g => hf fun s hsi => g _ (ideal_grow ((subset_insert b B).trans h) hsi)⟩
  obtain ⟨M,hsub,hM,hq⟩ := run_ad ht P ha hc hs
  have hn : ¬ Katetov (generatedIdeal M) ideal := fun ⟨f,hf⟩ => hq f hf
  exact ⟨M,hsub,mad_of_no_reduction hM hn,hn⟩

/-- The existence assertion of Corollary 43, with no extra hypotheses. -/
theorem exists_mad :
    ∃ M : Set (Set ℕ), MAD M ∧ ¬ Katetov (generatedIdeal M) ideal := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨M,_,hm,hn⟩ := extension ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨M,hm,hn⟩

end InfinitaryCombinatorics.MADTheory.Conv
