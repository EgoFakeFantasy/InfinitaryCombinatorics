import InfinitaryCombinatorics.Invariants.NullBasis
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Localization from null covers. A positive closed support disjoint from
a given null set is a Baire space. Each covered transversal eventually
misses every trial on a relatively open piece of that support. Independence
bounds how many columns a positive piece can miss in each row. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

def Caught (f : ℕ → ℕ) (S : ℕ → Finset ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, f n ∈ S n

private theorem support_away {A : Set (ℕ → Bool)} (ha : nullIdeal.Small (· ∈ A)) :
    ∃ K : Set (ℕ → Bool), IsClosed K ∧ K.Nonempty ∧ K ⊆ Aᶜ ∧
      ∀ U, IsOpen U → ∀ x ∈ K, x ∈ U → 0 < law (U ∩ K) := by
  obtain ⟨V,hv,ho,hm⟩ := A.exists_isOpen_lt_of_lt (μ := law) 1 (by
    change law A = 0 at ha
    rw [ha]; exact zero_lt_one)
  let ν := law.restrict Vᶜ
  have hν : 0 < ν univ := by
    unfold ν
    rw [Measure.restrict_apply_univ,measure_compl ho.measurableSet
      (measure_ne_top _ _),measure_univ]
    exact tsub_pos_of_lt hm
  refine ⟨ν.support,Measure.isClosed_support,(Measure.nonempty_inter_support_of_pos hν).mono
    inter_subset_right, ?_,?_⟩
  · exact (Measure.support_subset_of_isClosed ho.isClosed_compl
      (ae_restrict_mem ho.measurableSet.compl)).trans (compl_subset_compl.mpr hv)
  · intro U hu x hx hxu
    have h := (Measure.mem_support_iff_forall x).mp hx U (hu.mem_nhds hxu)
    rw [← measure_inter_conull (s := U) (Measure.measure_compl_support (μ := ν))] at h
    exact h.trans_le (Measure.restrict_le_self _)

private theorem missed_piece {K : Set (ℕ → Bool)} (hc : IsClosed K) (hk : K.Nonempty)
    {f : ℕ → ℕ} (hf : ∀ x ∈ K, x ∉ strikes f) :
    ∃ U, IsOpen U ∧ (U ∩ K).Nonempty ∧ ∃ N, ∀ n ≥ N,
      ∀ x ∈ U ∩ K, x (Nat.pair n (f n)) = false := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  letI : Nonempty K := hk.to_subtype
  let C (N : ℕ) : Set K := ⋂ n ≥ N, {x : K | x.val (Nat.pair n (f n)) = false}
  have hcl (N) : IsClosed (C N) := by
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const
  have hu : ⋃ N, C N = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp (show
      ¬ ∃ᶠ n in atTop, x.val (Nat.pair n (f n)) = true from hf x.val x.property))
    exact mem_iUnion.mpr ⟨N,mem_iInter₂.mpr fun n hn => Bool.eq_false_iff.mpr (hN n hn)⟩
  obtain ⟨N,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hcl hu
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior (C N)) from isOpen_interior)
  refine ⟨U,ho,⟨x.val,show x ∈ Subtype.val ⁻¹' U by rw [he]; exact hx,x.property⟩,N,?_⟩
  intro n hn y hy
  have hy' : (⟨y,hy.2⟩ : K) ∈ interior (C N) := he ▸ (show (⟨y,hy.2⟩ : K) ∈ Subtype.val ⁻¹' U from hy.1)
  exact mem_iInter₂.mp (show (⟨y,hy.2⟩ : K) ∈ C N from interior_subset hy') n hn

private theorem few_missed (n w : ℕ) (hw : ∀ m ≥ w, miss n ^ m < (2⁻¹ : ℝ≥0∞)^n)
    (s : Set (ℕ → Bool)) :
    ∃ F : Finset ℕ, F.card ≤ w ∧ ((2⁻¹ : ℝ≥0∞)^n < law s →
      ∀ k, (∀ x ∈ s, x (Nat.pair n k) = false) → k ∈ F) := by
  by_cases hs : (2⁻¹ : ℝ≥0∞)^n < law s
  · let T := {k | ∀ x ∈ s, x (Nat.pair n k) = false}
    have bound (F : Finset ℕ) (hF : ↑F ⊆ T) : F.card < w := by
      by_contra! hn
      exact (hw F.card hn).not_ge (hs.le.trans
        (row_bound n F (fun x hx k hk => hF hk x hx)))
    have ht : T.Finite := by
      by_contra hi
      obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq hi w
      exact (bound F hF).ne hc
    obtain ⟨F,hF⟩ := ht.exists_finset_coe
    exact ⟨F,(bound F hF.le).le,fun _ k hk => show k ∈ (↑F : Set ℕ) by rw [hF]; exact hk⟩
  · exact ⟨∅,by simp,fun h => (hs h).elim⟩

theorem null_localization :
    ∃ width : ℕ → ℕ, ∀ A : Set (ℕ → Bool), nullIdeal.Small (· ∈ A) →
      ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ width n) ∧
        ∀ f, strikes f ⊆ A → Caught f S := by
  have size (n : ℕ) := eventually_atTop.mp ((miss_decay n).eventually
    (gt_mem_nhds (ENNReal.pow_pos (by norm_num) n : (0 : ℝ≥0∞) < 2⁻¹ ^ n)))
  choose w hw using size
  obtain ⟨U,ho,hU⟩ := open_sequence
  refine ⟨fun n => (n+1)*w n,fun A ha => ?_⟩
  obtain ⟨K,hc,hk,hd,hp⟩ := support_away ha
  choose F hF hmem using fun n i => few_missed n (w n) (hw n) (U i ∩ K)
  refine ⟨fun n => (Finset.range (n+1)).biUnion (F n),fun n => ?_,?_⟩
  · simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul
      (Finset.range (n+1)) (F n) (w n) (fun i _ => hF n i)
  intro f hf
  obtain ⟨V,hv,⟨x,hx,hx'⟩,N,hN⟩ := missed_piece hc hk (f := f) fun _ h h' => hd h (hf h')
  obtain ⟨i,hi,hi'⟩ := hU V hv x hx
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually
      (gt_mem_nhds (hp _ (ho i) _ hx' hi)))
  refine ⟨max i (max N m),fun n hn => Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩⟩
  exact hmem n i (hm n (by omega)) _ fun y hy => hN n (by omega) y ⟨hi' hy.1,hy.2⟩

end InfinitaryCombinatorics.Invariants.Cichon
