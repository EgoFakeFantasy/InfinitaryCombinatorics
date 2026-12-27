import Formalizations.MeetingMADAdditive.Final

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

/-- The ordinary presentation before tagging: each natural belongs to
exactly one of the literal finite blocks. Nonemptiness of every row
is not needed for the classification. -/
structure NaturalPartition (C : RowSystem) : Prop where
  cover : ∀ x : ℕ, ∃ n, x ∈ C n
  unique : ∀ {x n m : ℕ}, x ∈ C n → x ∈ C m → n = m

noncomputable def partitionEquiv {C : RowSystem} (P : NaturalPartition C) :
    ℕ ≃ Point C := by
  classical
  let locate (x : ℕ) := (P.cover x).choose
  refine ⟨fun x => ⟨(locate x,x),(P.cover x).choose_spec⟩,fun p => p.val.2,?_,?_⟩
  · intro x
    rfl
  · intro p
    apply Subtype.ext
    exact Prod.ext (P.unique (P.cover p.val.2).choose_spec p.property) rfl

@[simp] theorem partitionEquiv_symm {C : RowSystem} (P : NaturalPartition C) (p : Point C) :
    (partitionEquiv P).symm p = p.val.2 := rfl

@[simp] theorem partitionEquiv_snd {C : RowSystem} (P : NaturalPartition C) (x : ℕ) :
    ((partitionEquiv P) x).val.2 = x := rfl

noncomputable def rawRowMass (C : RowSystem) (w : ℕ → ℝ≥0)
    (X : Set ℕ) (n : ℕ) : ℝ≥0 := by
  classical
  exact ∑ i ∈ C n, if i ∈ X then w i else 0

/-- Literal pullback of the ordinary block sum along the canonical
bijective tagging. No abstract rank comparison replaces this identity. -/
theorem rawRowMass_eq_tagged (C : RowSystem) (w : ℕ → ℝ≥0)
    (X : Set ℕ) (n : ℕ) :
    rawRowMass C w X n =
      rowMass C (fun p => w p.val.2) ((fun p : Point C => p.val.2) ⁻¹' X) n := by
  classical
  unfold rawRowMass rowMass
  exact (Finset.sum_attach (C n) (fun i => if i ∈ X then w i else 0)).symm

/-- This transport is literally the raw additive fragmented ideal,
as proved by the following exact smallness theorem. -/
def naturalAdditiveIdeal (C : RowSystem) (w : ℕ → ℝ≥0) : SetIdeal ℕ where
  Small X := (additiveIdeal C (fun p => w p.val.2)).Small (fun p => X p.val.2)
  empty_small := (additiveIdeal C _).empty_small
  subset_small h hsub := (additiveIdeal C _).subset_small h (fun p hp => hsub p.val.2 hp)
  union_small h h' := (additiveIdeal C _).union_small h h'

theorem naturalAdditive_small_iff (C : RowSystem) (w : ℕ → ℝ≥0) (X : Set ℕ) :
    (naturalAdditiveIdeal C w).Small (· ∈ X) ↔
      ∃ M : ℝ≥0, ∀ n, rawRowMass C w X n ≤ M := by
  change (∃ M : ℝ≥0, ∀ n,
    rowMass C (fun p => w p.val.2) ((fun p : Point C => p.val.2) ⁻¹' X) n ≤ M) ↔ _
  simp only [← rawRowMass_eq_tagged]

theorem natural_tagged_katetov (C : RowSystem) (w : ℕ → ℝ≥0) :
    Katetov (naturalAdditiveIdeal C w) (additiveIdeal C (fun p => w p.val.2)) :=
  ⟨fun p => p.val.2,fun _ h => h⟩

theorem tagged_natural_katetov {C : RowSystem} (P : NaturalPartition C) (w : ℕ → ℝ≥0) :
    Katetov (additiveIdeal C (fun p => w p.val.2)) (naturalAdditiveIdeal C w) := by
  refine ⟨partitionEquiv P,fun X hX => ?_⟩
  change (additiveIdeal C (fun p => w p.val.2)).Small
    (fun p => partitionEquiv P p.val.2 ∈ X)
  apply (additiveIdeal C _).subset_small hX
  intro p hp
  simpa only [← partitionEquiv_symm P p,Equiv.apply_symm_apply] using hp

theorem natural_additive_dichotomy {C : RowSystem} (P : NaturalPartition C) (w : ℕ → ℝ≥0)
    (hp : (naturalAdditiveIdeal C w).IsProper) :
    (Katetov (naturalAdditiveIdeal C w) edFinIdeal ∨ SummableBelow (naturalAdditiveIdeal C w)) ∧
    ¬ (Katetov (naturalAdditiveIdeal C w) edFinIdeal ∧ SummableBelow (naturalAdditiveIdeal C w)) := by
  have hT : (additiveIdeal C (fun p => w p.val.2)).IsProper := hp
  have ht := additive_dichotomy hT
  refine ⟨?_,fun h => summableBelow_incompatible_edFin h.2 h.1⟩
  rcases ht.1 with h | h
  · exact Or.inl ((natural_tagged_katetov C w).trans h)
  · obtain ⟨v,hv,hp,ht,hk⟩ := h
    exact Or.inr ⟨v,hv,hp,ht,hk.trans (tagged_natural_katetov P w)⟩

/-- A bijective Katětov map transfers tallness in the indicated
direction. Both maps for the partition equivalence are bijective. -/
theorem tall_of_equiv_reduction {X Y : Type} {I : SetIdeal X} {J : SetIdeal Y}
    (e : Y ≃ X) (red : KatetovMap I J e) (ht : Tall I) : Tall J := by
  intro S hS
  have hImage : (e '' S).Infinite := hS.image e.injective.injOn
  obtain ⟨T,hsub,hi,hs⟩ := ht _ hImage
  refine ⟨e ⁻¹' T,?_,?_,red T hs⟩
  · intro y hy
    obtain ⟨z,hz,he⟩ := hsub hy
    exact (e.injective he) ▸ hz
  · rw [← e.image_symm_eq_preimage]
    exact hi.image e.symm.injective.injOn

theorem natural_tall_iff_tagged {C : RowSystem} (P : NaturalPartition C) (w : ℕ → ℝ≥0) :
    Tall (naturalAdditiveIdeal C w) ↔ Tall (additiveIdeal C (fun p => w p.val.2)) := by
  let e := partitionEquiv P
  have red : KatetovMap (naturalAdditiveIdeal C w) (additiveIdeal C (fun p => w p.val.2)) e.symm :=
    fun _ h => h
  have red' : KatetovMap (additiveIdeal C (fun p => w p.val.2)) (naturalAdditiveIdeal C w) e := by
    intro X hX
    change (additiveIdeal C (fun p => w p.val.2)).Small (fun p => e p.val.2 ∈ X)
    apply (additiveIdeal C _).subset_small hX
    intro p hp
    exact e.apply_symm_apply p ▸ hp
  exact ⟨tall_of_equiv_reduction e.symm red,tall_of_equiv_reduction e red'⟩

theorem natural_additive_tall_iff_bounded {C : RowSystem} (P : NaturalPartition C)
    (w : ℕ → ℝ≥0) :
    Tall (naturalAdditiveIdeal C w) ↔ ∃ M : ℝ≥0, ∀ x, w x ≤ M := by
  rw [natural_tall_iff_tagged P,additive_tall_iff]
  refine ⟨fun ⟨M,hM⟩ => ⟨M,fun x => ?_⟩,fun ⟨M,hM⟩ => ⟨M,fun p => hM p.val.2⟩⟩
  simpa only [partitionEquiv_snd] using hM ((partitionEquiv P) x)

theorem natural_additive_nontall_katetov_fin {C : RowSystem} (P : NaturalPartition C)
    (w : ℕ → ℝ≥0) (ht : ¬ Tall (naturalAdditiveIdeal C w)) :
    Katetov (naturalAdditiveIdeal C w) (finiteSet ℕ) :=
  (natural_tagged_katetov C w).trans
    (additive_nontall_katetov_fin (fun h => ht ((natural_tall_iff_tagged P w).mpr h)))

theorem natural_additive_tall_edFin_iff_high {C : RowSystem} (P : NaturalPartition C)
    (w : ℕ → ℝ≥0) (hp : (naturalAdditiveIdeal C w).IsProper)
    (ht : Tall (naturalAdditiveIdeal C w)) :
    Katetov (naturalAdditiveIdeal C w) edFinIdeal ↔
      ∃ ε : ℝ≥0, 0 < ε ∧ ¬ (naturalAdditiveIdeal C w).Small (fun x => ε ≤ w x) := by
  have htag := additive_tall_edFin_iff_positive_high (C := C) (w := fun p => w p.val.2)
    hp ((natural_tall_iff_tagged P w).mp ht)
  exact ⟨fun h => htag.mp ((tagged_natural_katetov P w).trans h),
    fun h => (natural_tagged_katetov C w).trans (htag.mpr h)⟩

theorem natural_additive_edFin_iff_no_any_tall_summable {C : RowSystem}
    (P : NaturalPartition C) (w : ℕ → ℝ≥0) (hp : (naturalAdditiveIdeal C w).IsProper) :
    Katetov (naturalAdditiveIdeal C w) edFinIdeal ↔
      ¬ ∃ v : ℕ → ℝ≥0, Tall (summableIdeal v) ∧
        Katetov (summableIdeal v) (naturalAdditiveIdeal C w) := by
  refine ⟨?_,?_⟩
  · rintro h ⟨v,ht,hK⟩
    exact tall_summable_not_katetov_edFin v ht (hK.trans h)
  · intro h
    rcases (natural_additive_dichotomy P w hp).1 with e | e
    · exact e
    · obtain ⟨v,_,_,ht,hK⟩ := e
      exact (h ⟨v,ht,hK⟩).elim

/-- Expanded analytic form: the second side contains a strictly
positive real weight sequence tending to zero with divergent total. -/
theorem summableBelow_iff_weights {X : Type} (J : SetIdeal X) :
    SummableBelow J ↔ ∃ v : ℕ → ℝ≥0,
      (∀ n, 0 < v n) ∧ (∑' n, (v n : ℝ≥0∞)) = ∞ ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, (v n : ℝ≥0∞) ≤ ε) ∧
      Katetov (summableIdeal v) J := by
  unfold SummableBelow
  simp only [summable_proper,summable_tall_iff]

end Formalizations.MeetingMADAdditive