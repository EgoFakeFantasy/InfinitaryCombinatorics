import InfinitaryCombinatorics.PCF.FixedUniversality
import InfinitaryCombinatorics.PCF.SingleBlockPp
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Countable support and simultaneous tails of lower singulars

The `cf = ℵ₁` comparison in Shelah, *Cardinal Arithmetic*, Ch. IX,
Claim 1.7. A single family is fixed before the countable support; in
particular, choosing a new product family for every support does not
give this assertion.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

/-- Strict tail domination on arbitrary countable subsets of a region.
The family is in the full original product. -/
def CountableTailOn (a : I → Cardinal.{u}) (μ : Cardinal.{u}) (B : Set I) : Prop :=
  ∃ D : Set (Section a), #D ≤ Order.succ μ ∧
    ∀ S ⊆ B, #S ≤ ℵ₀ → ∀ g : Section a, ∃ f ∈ D,
      ∃ ξ < μ, ∀ i ∈ S, ξ < a i → g i < f i

/-- A union of regions cut out by bounds on the actual regular labels. -/
def labelBands (a : I → Cardinal.{u}) (lo hi : J → Cardinal.{u}) : Set I :=
  {i | ∃ j, lo j ≤ a i ∧ a i < hi j}

theorem CountableTailOn.mono {B C : Set I} (h : CountableTailOn a μ C) (hBC : B ⊆ C) :
    CountableTailOn a μ B := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨D,hD,fun S hS => he S (hS.trans hBC)⟩

theorem CountableTailOn.bad {B : Set I} (h : ¬ CountableTailOn a μ B)
    {D : Set (Section a)} (hD : #D ≤ Order.succ μ) :
    ∃ S ⊆ B, #S ≤ ℵ₀ ∧ ∃ g : Section a, ∀ f ∈ D, ∀ ξ < μ,
      ∃ i ∈ S, ξ < a i ∧ f i ≤ g i := by
  classical
  have hh : ¬ (∀ S ⊆ B, #S ≤ ℵ₀ → ∀ g : Section a, ∃ f ∈ D,
      ∃ ξ < μ, ∀ i ∈ S, ξ < a i → g i < f i) := fun hp => h ⟨D,hD,hp⟩
  push Not at hh
  obtain ⟨S,hS,hs,g,hg⟩ := hh
  exact ⟨S,hS,hs,g,fun f hf ξ hξ => hg f hf ξ hξ⟩

theorem CountableTailOn.univ_iff (ha : ∀ i, a i < μ) :
    CountableTailOn a μ univ ↔
      ∃ D : Set (Section a), #D ≤ Order.succ μ ∧ SparseDominating a ℵ₁ μ D := by
  rw [← succ_aleph0]
  constructor
  · rintro ⟨D,hD,he⟩
    exact ⟨D,hD,fun S hs v => by
      obtain ⟨f,hf,ξ,hξ,hh⟩ := he S (subset_univ _) (Order.lt_succ_iff.mp hs) v
      exact ⟨f,hf,ξ,hξ,fun i hi hgt _ => hh i hi hgt⟩⟩
  rintro ⟨D,hD,he⟩
  exact ⟨D,hD,fun S _ hs v => by
    obtain ⟨f,hf,ξ,hξ,hh⟩ := he S (Order.lt_succ_iff.mpr hs) v
    exact ⟨f,hf,ξ,hξ,fun i hi hgt => hh i hi hgt (ha i)⟩⟩

/-- On a prescribed progressive product, SSH supplies pointwise
strict domination. The subsequent use on every countable support
requires one family rather than removal of this progressivity guard. -/
theorem ShelahStrong.pointwise_domination_family (h : ShelahStrong.{u})
    (hm : ℵ₀ ≤ μ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ha : ∀ i, a i ≤ μ) :
    ∃ D : Set (Section a), #D ≤ Order.succ μ ∧
      ∀ g : Section a, ∃ f ∈ D, ∀ i, g i < f i := by
  classical
  by_cases hn : Nonempty I
  · letI : Nonempty I := hn
    obtain ⟨D,hd,hD⟩ := Order.exists_cof_eq (Section a)
    refine ⟨D,hD.trans_le (h.possible_le_succ hr hp ha (pointwise_maximum hr hp).1),?_⟩
    intro g
    have hg (i : I) : ∃ x : Point (a i), g i < x := by
      letI := Cardinal.noMaxOrder (hr i).aleph0_le
      exact exists_gt _
    choose u hu using hg
    obtain ⟨f,hf,he⟩ := hd u
    exact ⟨f,hf,fun i => (hu i).trans_le (he i)⟩
  letI : IsEmpty I := not_nonempty_iff.mp hn
  refine ⟨{fun i => isEmptyElim i}, ?_, fun _ => ⟨_,mem_singleton _,fun i => isEmptyElim i⟩⟩
  rw [mk_singleton]
  exact one_lt_aleph0.le.trans (hm.trans (Order.le_succ _))

/-- For any fixed countable array of lower singulars of cofinality
`ℵ₁`, individual lower cutoffs can be chosen before the countable input.
The witnesses can satisfy different cutoff levels at different rows. -/
theorem ShelahStrong.countable_tail_bands (h : ShelahStrong.{u}) (hm : ℵ₁ < μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, ℵ₁ < a i)
    (hJ : #J ≤ ℵ₀) (k : J → Cardinal.{u})
    (hk : ∀ j, ℵ₁ < k j ∧ k j < μ ∧ (k j).ord.cof = ℵ₁) :
    ∃ b : J → Cardinal.{u}, (∀ j, b j < k j) ∧
      CountableTailOn a μ (labelBands a b k) := by
  classical
  let κ := Order.succ (ℵ₁ : Cardinal.{u})
  have hkS (j : J) : (k j).IsSingular :=
    ⟨aleph0_lt_aleph_one.le.trans (hk j).1.le, ((hk j).2.2.trans_lt (hk j).1).ne⟩
  have hc (j : J) : StrictCoverBound (Point (k j)) (k j) κ 2 (Order.succ (k j)) := by
    have hcf := (hk j).2.2
    obtain ⟨P,hP,hsize,hcov⟩ := all_single_blocks_of_minimal_pp (hkS j)
      (hcf.symm ▸ aleph0_lt_aleph_one) (h _ (hkS j))
    exact ⟨P,hP,hsize,fun S hS => by
      obtain ⟨B,hB,hsub⟩ := hcov S (hS.trans_le (Order.succ_le_iff.mpr (hk j).1))
      exact ⟨{B},singleton_subset_iff.mpr hB,by simp,by simpa using hsub⟩⟩
  have inside (j : J) : ∃ d : Point (Order.succ (k j)) → Section a, SparseTail a κ (k j) d := by
    obtain ⟨F,hF,hFs⟩ := (hc j).sparse_dominating (hkS j).aleph0_le hr
    obtain ⟨d,hd,_⟩ := hFs.to_increasing (hkS j) hr hF
    exact ⟨d,hd⟩
  choose d hd using inside
  obtain ⟨P,hP,hPd⟩ := h.pointwise_domination_family
    (a := fun j => Order.succ (k j)) (aleph0_lt_aleph_one.le.trans hm.le)
    (fun j => isRegular_succ (hkS j).aleph0_le)
    (fun j => hJ.trans_lt ((hkS j).aleph0_le.trans_lt (Order.lt_succ _)))
    (fun j => Order.succ_le_iff.mpr (hk j).2.1)
  have assemble (p : P) : ∃ f : Section a, ∀ j i, d j (p.val j) i < f i :=
    section_bound hr (fun i => hJ.trans_lt (aleph0_lt_aleph_one.trans (ha i)))
      (fun j => d j (p.val j))
  choose f hf using assemble
  let D := range f
  have hD : #D ≤ Order.succ μ := mk_range_le.trans hP
  have ladder (j : J) : ∃ t : Point (ℵ₁ : Cardinal.{u}) → Cardinal.{u},
      StrictMono t ∧ Factors t (k j) := by
    obtain ⟨t,ht,ht',_⟩ := singular_scale (hkS j)
    exact (hk j).2.2 ▸ ⟨t,ht,ht'⟩
  choose t ht hT using ladder
  by_contra! hn
  have bad (s : Point (ℵ₁ : Cardinal.{u})) := CountableTailOn.bad
    (hn (fun j => t j s) fun j => (hT j).below s) hD
  choose A hA hAs g hg using bad
  let S : Set I := ⋃ s, A s
  have hS : #S ≤ ℵ₁ := union_size aleph0_lt_aleph_one.le (mk_ord_toType _).le
    (fun s => (hAs s).trans aleph0_lt_aleph_one.le)
  obtain ⟨v,hv⟩ := section_bound hr (fun i => (mk_ord_toType _).trans_lt (ha i)) g
  have compare (j : J) := hd j S (Order.lt_succ_iff.mpr hS) v
  choose p hp using compare
  obtain ⟨q,hq,hq'⟩ := hPd p
  choose ρ hρ hρ' using fun j => hp j (q j) (hq' j)
  choose s hs using fun j => (hT j).tend (ρ j) (hρ j)
  obtain ⟨s₀,hs₀⟩ := strict_bound isRegular_aleph_one (hJ.trans_lt aleph0_lt_aleph_one) s
  obtain ⟨i,hi,_,he⟩ := hg s₀ (f ⟨q,hq⟩) (mem_range_self _) 0 (aleph0_pos.trans
    (aleph0_lt_aleph_one.trans hm))
  obtain ⟨j,hlo,hhi⟩ := hA s₀ hi
  have hiS : i ∈ S := mem_iUnion.mpr ⟨s₀,hi⟩
  have hlt : ρ j < a i := (hs j s₀ (hs₀ j).le).trans_le hlo
  exact he.not_gt ((hv s₀ i).trans ((hρ' j i hiS hlt hhi).trans (hf ⟨q,hq⟩ j i)))

end InfinitaryCombinatorics.PCF
