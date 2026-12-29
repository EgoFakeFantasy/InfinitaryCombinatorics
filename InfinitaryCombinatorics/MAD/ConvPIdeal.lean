import InfinitaryCombinatorics.MAD.ConvEscape
import Mathlib.Topology.Sequences

/-!
# Tall P-ideals and the convergent sequence ideal

Given a proposed reduction, avoid the countably many accumulation points
of its individual fibres. At each of infinitely many fresh centres a
convergent row has infinite image. Tallness gives a small infinite subset
of each image and the P-property collects these into a single small set.
Its preimage then has too many accumulation points for conv.
-/
namespace InfinitaryCombinatorics
open Set Filter Topology Cardinal SetIdeal MADTheory

namespace MADTheory.Conv

theorem tall : Tall ideal := by
  intro s hs
  let u := hs.natEmbedding s
  let v (n : ℕ) : Icc (0 : ℝ) 1 := ⟨val (u n).val,(u n).val.property⟩
  obtain ⟨x,e,he,hx⟩ := CompactSpace.tendsto_subseq v
  let w (n : ℕ) := (u (e n)).val
  have hi : Function.Injective w :=
    Subtype.val_injective.comp (u.injective.comp he.injective)
  have hw : range w ∈ rows :=
    ⟨w,rfl,x.val,(continuous_subtypeVal.tendsto x).comp hx⟩
  exact ⟨range w,range_subset_iff.mpr (fun n => (u (e n)).property),
    infinite_range_of_injective hi,inIdeal_of_mem hw⟩

/-- Rows at distinct centres whose images are infinite. Only the
singleton tests for the proposed reduction are needed in this step. -/
theorem infinite_images {X : Type} [Countable X] {f : Point → X}
    (hf : ∀ i, ideal.Small (· ∈ {p | f p = i})) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ ∃ u : ℕ → ℕ → Point,
      ∀ n, Tendsto (val ∘ u n) atTop (𝓝 (y n)) ∧ (f '' range (u n)).Infinite := by
  choose K hK hsp using fun i => sparse_of_small (hf i)
  let S := Ioo (0 : ℝ) 1 \ ⋃ i, K i
  have hi : S.Infinite := by
    intro fin
    have count := fin.countable.union (countable_iUnion fun i => (hK i).countable)
    have sub : Ioo (0 : ℝ) 1 ⊆ S ∪ ⋃ i, K i :=
      fun x hx => (em (x ∈ ⋃ i, K i)).elim Or.inr fun h => Or.inl ⟨hx,h⟩
    have hle := le_aleph0_iff_set_countable.mpr (count.mono sub)
    rw [mk_Ioo_real zero_lt_one] at hle
    exact aleph0_lt_continuum.not_ge hle
  let q := hi.natEmbedding S
  let y (n : ℕ) := (q n).val
  have hm (n) : y n ∈ S := (q n).property
  choose u hu ht _ using fun n => row (hm n).1.1 (hm n).1.2 le_rfl
  refine ⟨y,Subtype.val_injective.comp q.injective,u,fun n => ⟨ht n,?_⟩⟩
  intro fin
  have finite (i : X) : ({p | f p = i} ∩ range (u n)).Finite :=
    (hsp i (y n) (fun h => (hm n).2 (mem_iUnion_of_mem i h))).finite_row (ht n)
  apply hu n
  apply (fin.biUnion fun i _ => finite i).subset
  exact fun p hp => mem_iUnion₂.mpr ⟨f p,mem_image_of_mem f hp,rfl,hp⟩

end MADTheory.Conv

namespace SetIdeal

theorem PIdeal.not_katetov_conv {X : Type} [Countable X] {I : SetIdeal X}
    (hp : PIdeal I) (hj : Admissible I) (ht : Tall I) : ¬ Katetov I Conv.ideal := by
  rintro ⟨f,hf⟩
  obtain ⟨y,hy,u,hu⟩ := Conv.infinite_images (f := f) (fun i => hf {i} (hj.2 i))
  choose a ha hi hs using fun n => ht _ (hu n).2
  obtain ⟨s,hsm,sub⟩ := hp a hs
  obtain ⟨F,hF,hsp⟩ := Conv.sparse_of_small (hf s hsm)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (infinite_range_of_injective hy).exists_notMem_finite hF
  have fin := (hsp _ hn).finite_row (hu n).1
  apply hi n
  apply ((sub n).union (fin.image f)).subset
  intro i h
  by_cases e : i ∈ s
  · obtain ⟨p,hp,rfl⟩ := ha n h
    exact Or.inr ⟨p,⟨e,hp⟩,rfl⟩
  exact Or.inl ⟨h,e⟩

theorem PIdeal.tall_iff_not_conv {I : SetIdeal ℕ} (hp : PIdeal I) (hj : Admissible I) :
    Tall I ↔ ¬ Katetov I Conv.ideal := by
  refine ⟨hp.not_katetov_conv hj,fun hn => ?_⟩
  apply (tall_iff_not_katetov_fin hj).mpr
  intro hk
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Conv.Point
  exact hn (hk.trans ⟨f,fun s hs =>
    inIdeal_of_finite Conv.rows ((show s.Finite from hs).preimage (f := f) hf.injOn)⟩)

end SetIdeal

theorem MADTheory.Conv.not_pIdeal : ¬ PIdeal Conv.ideal :=
  fun hp => hp.not_katetov_conv Conv.admissible Conv.tall (Katetov.refl _)

end InfinitaryCombinatorics
