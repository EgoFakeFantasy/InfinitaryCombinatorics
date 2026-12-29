import Formalizations.KatetovMaximalMADSplitting.Selection

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants
open scoped Cardinal

private theorem homogeneous_thin {ι : Type} (hc : #ι < R0.splittingNumber)
    (T : ι → Set ℕ) {X : Set ℕ} (hX : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∃ v : ι → Bool, ∀ i, AlmostSubset Y (side (T i) (v i)) := by
  classical
  obtain ⟨Y,hY,hYi,hs⟩ := thin_tests hX (mk_range_le.trans_lt hc : #(range T) < R0.splittingNumber)
  have ex (i : ι) : ∃ v : Bool, AlmostSubset Y (side (T i) v) := by
    have h := hs _ (mem_range_self i)
    rw [split_sides] at h
    push Not at h
    obtain ⟨u,hu⟩ := h
    refine ⟨!u,?_⟩
    rw [side_flip]
    simpa [AlmostSubset, diff_eq, compl_compl] using hu
  choose v hv using ex
  exact ⟨Y,hY,hYi,v,hv⟩

private theorem finite_error_cutoff {ι : Type} (hc : #ι < boundingNumber)
    (E : ι → ℕ → Set ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, ∃ N, ∀ n ≥ N, (E i n).Finite → ∀ x ∈ E i n, x ≤ g n := by
  classical
  have cut (i : ι) (n : ℕ) : ∃ m : ℕ, (E i n).Finite → ∀ x ∈ E i n, x ≤ m := by
    by_cases h : (E i n).Finite
    · obtain ⟨m,hm⟩ := h.bddAbove
      exact ⟨m,fun _ _ hx => hm hx⟩
    exact ⟨0,fun hf => (h hf).elim⟩
  choose d hd using cut
  have hb : ∃ g, ∀ i, EventuallyLE (d i) g := by
    by_contra hn
    have hc' : boundingNumber ≤ #(range d) := csInf_le' ⟨range d,fun ⟨g,hg⟩ => hn ⟨g,fun i => hg _ (mem_range_self i)⟩,rfl⟩
    exact hc.not_ge (hc'.trans mk_range_le)
  obtain ⟨g,hg⟩ := hb
  exact ⟨g,fun i => by obtain ⟨N,hN⟩ := hg i; exact ⟨N,fun n hn hf x hx => (hd i n hf x hx).trans (hN n hn)⟩⟩

private theorem finite_iUnion_eventual_empty (E : ℕ → Set ℕ)
    (hf : ∀ n, (E n).Finite) (he : ∃ N, ∀ n ≥ N, E n = ∅) : (⋃ n, E n).Finite := by
  obtain ⟨N,hN⟩ := he
  apply ((finite_lt_nat N).biUnion (fun n _ => hf n)).subset
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  have hl : n < N := by
    by_contra! h
    rw [hN n h] at hn
    exact hn
  exact mem_iUnion₂.mpr ⟨n,hl,hn⟩

private theorem cut_union_errors {ι : Type} (hc : #ι < boundingNumber)
    (Z : ℕ → Set ℕ) (hZ : ∀ n, (Z n).Infinite)
    (E : ι → ℕ → Set ℕ) (hE : ∀ i n, (Z n ∩ E i n).Finite) :
    ∃ W : ℕ → Set ℕ, (∀ n, W n ⊆ Z n ∧ (W n).Infinite) ∧
      ∀ i, ∃ N, ∀ n ≥ N, W n ∩ E i n = ∅ := by
  obtain ⟨g,hg⟩ := finite_error_cutoff hc (fun i n => Z n ∩ E i n)
  let W (n : ℕ) := Z n \ {x | x ≤ g n}
  refine ⟨W,fun n => ⟨diff_subset,(hZ n).diff (finite_le_nat _)⟩,fun i => ?_⟩
  obtain ⟨N,hN⟩ := hg i
  refine ⟨N,fun n hn => eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  exact hx.1.2 (hN n hn (hE i n) x ⟨hx.1.1,hx.2⟩)

/-- Simultaneous refinement for a positive set, deciding fewer than b predicates
and avoiding fewer than b generated-ideal sets, under b ≤ s. -/
theorem small_refine_raw {ι υ : Type} {A : Set (Set ℕ)} {X : Set ℕ}
    (hbs : boundingNumber ≤ R0.splittingNumber) (hi : #ι < boundingNumber)
    (hu : #υ < boundingNumber) (ha : ADFamily A) (hX : ¬ InIdeal A X)
    (T : ι → Set ℕ) (F : υ → Set ℕ) (hF : ∀ j, InIdeal A (F j)) :
    ∃ Y ⊆ X, ¬ InIdeal A Y ∧ (∃ v : ι → Bool, ∀ i, AlmostSubset Y (side (T i) (v i))) ∧
      ∀ j, (Y ∩ F j).Finite := by
  classical
  have orth_case (B : Set ℕ) (hB : B ⊆ X) (hBi : B.Infinite) (hBo : B ∈ Orthogonal A) :
      ∃ Y ⊆ X, ¬ InIdeal A Y ∧ (∃ v : ι → Bool, ∀ i, AlmostSubset Y (side (T i) (v i))) ∧
      ∀ j, (Y ∩ F j).Finite := by
    obtain ⟨Y,hY,hYi,hv⟩ := homogeneous_thin (hi.trans_le hbs) T hBi
    have hYo : Y ∈ Orthogonal A := fun a ham => (hBo a ham).subset (inter_subset_inter_left _ hY)
    exact ⟨Y,hY.trans hB,orthogonal_positive hYi hYo,hv,fun j => orthogonal_generated_iff.mpr hYo _ (hF j)⟩
  by_cases h : ∃ B ⊆ X, B.Infinite ∧ B ∈ Orthogonal A
  · obtain ⟨B,hB,hBi,hBo⟩ := h
    exact orth_case B hB hBi hBo
  have htrace : boundingNumber ≤ #(traces A X) := by
    by_contra! he
    exact h (escape_of_small_traces ha hX (he.trans_le boundingNumber_le_almostDisjointnessNumber))
  let D0 := ⋃ j, traces A (F j)
  have hD0 : #D0 < boundingNumber := by
    apply (union_bound (κ := max ℵ₀ #υ) (le_max_left _ _) (le_max_right _ _)
      (fun j => traces A (F j)) (fun j => (le_aleph0_iff_set_countable.mpr
        (ideal_traces_finite ha (hF j)).countable).trans (le_max_left _ _))).trans_lt
    exact max_lt aleph0_lt_boundingNumber hu
  have hclean : (traces A X \ D0).Infinite := by
    intro hf
    have hle := (mk_le_mk_of_subset (show traces A X ⊆ (traces A X \ D0) ∪ D0 by
      intro x hx; by_cases hh : x ∈ D0; exact Or.inr hh; exact Or.inl ⟨hx,hh⟩)).trans
      (mk_union_le _ _)
    exact htrace.not_gt (hle.trans_lt (add_lt_of_lt aleph0_lt_boundingNumber.le
      ((le_aleph0_iff_set_countable.mpr hf.countable).trans_lt aleph0_lt_boundingNumber) hD0))
  let e := hclean.natEmbedding (traces A X \ D0)
  let a (n : ℕ) := (e n).val
  have haA (n) : a n ∈ A := (e n).property.1.1
  have hainj : Function.Injective a := Subtype.val_injective.comp e.injective
  have havoid (n : ℕ) (j : υ) : (a n ∩ F j).Finite := by
    rw [inter_comm]; exact not_infinite.mp (fun hin =>
      (e n).property.2 (mem_iUnion.mpr ⟨j,haA n,hin⟩))
  choose Z hZ hZi v hv using fun n => homogeneous_thin (hi.trans_le hbs) T (e n).property.1.2
  let signs (i : ι) := {n : ℕ | v n i = true}
  obtain ⟨D,hD,hDi,w,hw⟩ := homogeneous_thin (hi.trans_le hbs) signs (X := univ) infinite_univ
  let k := hDi.natEmbedding D
  let l (n : ℕ) := (k n).val
  have hli : Function.Injective l := Subtype.val_injective.comp k.injective
  have converge (i : ι) : ∃ N, ∀ n ≥ N, v (l n) i = w i := by
    have hf := (hw i).preimage hli.injOn
    obtain ⟨m,hm⟩ := hf.bddAbove
    refine ⟨m+1,fun n hn => ?_⟩
    by_contra hne
    have hmem : l n ∈ D \ side (signs i) (w i) := by
      refine ⟨(k n).property,?_⟩
      cases hwi : w i <;> cases hvi : v (l n) i <;> simp_all [side, signs]
    exact (show ¬ n ≤ m by omega) (hm hmem)
  let Support := {B ∈ A | ∃ Y ⊆ B ∩ X, Y.Infinite ∧ ∀ i, AlmostSubset Y (side (T i) (w i))}
  by_cases hin : (Support \ D0).Infinite
  · let z := hin.natEmbedding (Support \ D0)
    choose U hU hUi hUs using fun n => (z n).property.1.2
    obtain ⟨g,hg⟩ := finite_error_cutoff hi (fun i n => U n \ side (T i) (w i))
    obtain ⟨d,hd⟩ := finite_error_cutoff hu (fun j n => U n ∩ F j)
    let W (n : ℕ) := U n \ {x | x ≤ max (g n) (d n)}
    have hWi (n) : (W n).Infinite := (hUi n).diff (finite_le_nat _)
    have hWsub (n) : W n ⊆ U n := diff_subset
    let Y := ⋃ n, W n
    refine ⟨Y,fun x hx => ?_,?_,⟨w,fun i => ?_⟩,fun j => ?_⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (hU n (hWsub n hn)).2
    · intro hsmall
      apply (infinite_range_of_injective (f := fun n => (z n).val) (Subtype.val_injective.comp z.injective))
      apply (ideal_traces_finite ha hsmall).subset
      rintro _ ⟨n,rfl⟩
      exact ⟨(z n).property.1.1,(hWi n).mono fun x hx =>
        ⟨mem_iUnion.mpr ⟨n,hx⟩,(hU n (hWsub n hx)).1⟩⟩
    · obtain ⟨N,hN⟩ := hg i
      apply (finite_iUnion_eventual_empty (fun n => W n \ side (T i) (w i))
        (fun n => (hUs n i).subset (diff_subset_diff_left (hWsub n))) ⟨N,fun n hn => ?_⟩).subset
      · intro x hx
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
        exact mem_iUnion.mpr ⟨n,hn,hx.2⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1.2 ((hN n hn (hUs n i) x ⟨hx.1.1,hx.2⟩).trans (le_max_left _ _))
    · have fin (n : ℕ) : (U n ∩ F j).Finite := by
        have h' : ((z n).val ∩ F j).Finite := by
          rw [inter_comm]; exact not_infinite.mp (fun he => (z n).property.2
            (mem_iUnion.mpr ⟨j,(z n).property.1.1,he⟩))
        exact h'.subset (inter_subset_inter_left _ ((hU n).trans inter_subset_left))
      obtain ⟨N,hN⟩ := hd j
      apply (finite_iUnion_eventual_empty (fun n => W n ∩ F j)
        (fun n => (fin n).subset (inter_subset_inter_left _ (hWsub n))) ⟨N,fun n hn => ?_⟩).subset
      · intro x hx
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
        exact mem_iUnion.mpr ⟨n,hn,hx.2⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1.2 ((hN n hn (fin n) x ⟨hx.1.1,hx.2⟩).trans (le_max_right _ _))
  · have hSsmall : #Support < boundingNumber := by
      apply ((mk_le_mk_of_subset (show Support ⊆ (Support \ D0) ∪ D0 by
        intro x hx; by_cases he : x ∈ D0; exact Or.inr he; exact Or.inl ⟨hx,he⟩)).trans
        (mk_union_le _ _)).trans_lt
      exact add_lt_of_lt aleph0_lt_boundingNumber.le
        ((le_aleph0_iff_set_countable.mpr (not_infinite.mp hin).countable).trans_lt aleph0_lt_boundingNumber) hD0
    obtain ⟨g,hg⟩ := finite_error_cutoff hi (fun i n => Z (l n) \ side (T i) (v (l n) i))
    obtain ⟨d,hd⟩ := finite_error_cutoff hSsmall (fun B : Support => fun n => Z (l n) ∩ B.val)
    choose x hx hxl using fun n => infinite_tail_point (hZi (l n)) (g n + d n + n + 1)
    let Y := range x
    have hYi : Y.Infinite := by
      intro hf
      obtain ⟨m,hm⟩ := hf.bddAbove
      have h1 := hm (mem_range_self m : x m ∈ Y)
      have h2 := hxl m
      omega
    have hYX : Y ⊆ X := by rintro _ ⟨n,rfl⟩; exact (hZ _ (hx n)).1
    have pat (i : ι) : AlmostSubset Y (side (T i) (w i)) := by
      obtain ⟨N,hN⟩ := hg i
      obtain ⟨K,hK⟩ := converge i
      apply ((finite_lt_nat (max N K)).image x).subset
      rintro _ ⟨⟨n,rfl⟩,hn⟩
      refine ⟨n,show n < max N K from lt_of_not_ge fun he => ?_,rfl⟩
      rw [← hK n ((le_max_right _ _).trans he)] at hn
      have le := hN n ((le_max_left _ _).trans he) (hv _ i) _ ⟨hx n,hn⟩
      have h2 := hxl n
      omega
    have ho : Y ∈ Orthogonal A := by
      intro B hB
      by_contra hf
      have hBi : (Y ∩ B).Infinite := not_finite.mp hf
      have hBs : B ∈ Support := ⟨hB,Y ∩ B,fun _ he => ⟨he.2,hYX he.1⟩,hBi,
        fun i => (pat i).subset (diff_subset_diff_left inter_subset_left)⟩
      let u : Support := ⟨B,hBs⟩
      obtain ⟨N,hN⟩ := hd u
      by_cases he : ∃ n, a (l n) = B
      · obtain ⟨K,hK⟩ := he
        apply hBi
        apply (((finite_lt_nat N).union (finite_singleton K)).image x).subset
        rintro _ ⟨⟨n,rfl⟩,hn⟩
        refine ⟨n,?_ ,rfl⟩
        by_contra hbad
        have hnN : N ≤ n := le_of_not_gt (fun h => hbad (Or.inl h))
        have hnK : n ≠ K := fun h => hbad (Or.inr h)
        have hne : a (l n) ≠ B := fun h => hnK (hli (hainj (h.trans hK.symm)))
        have hh := (ha.2 _ (haA _) _ hB hne).subset (inter_subset_inter_left _ ((hZ _).trans inter_subset_right))
        have h1 := hN n hnN hh _ ⟨hx n,hn⟩
        have h2 := hxl n
        omega
      · apply hBi
        apply ((finite_lt_nat N).image x).subset
        rintro _ ⟨⟨n,rfl⟩,hn⟩
        refine ⟨n,show n < N from lt_of_not_ge fun h => ?_,rfl⟩
        have hh := (ha.2 _ (haA _) _ hB (fun h => he ⟨n,h⟩)).subset
          (inter_subset_inter_left _ ((hZ _).trans inter_subset_right))
        have h1 := hN n h hh _ ⟨hx n,hn⟩
        have h2 := hxl n
        omega
    exact orth_case Y hYX hYi ho

/-- The row form retains actual original indices via an embedding, and
each predicate and forbidden set is satisfied on all sufficiently late whole rows. -/
theorem small_refine_rows {ι υ : Type} {A : Set (Set ℕ)}
    (hbs : boundingNumber ≤ R0.splittingNumber) (hi : #ι < boundingNumber)
    (hu : #υ < boundingNumber) (ha : ADFamily A) (X : ℕ → Set ℕ)
    (hX : {n | ¬ InIdeal A (X n)}.Infinite)
    (T : ι → Set ℕ) (F : υ → Set ℕ) (hF : ∀ j, InIdeal A (F j)) :
    ∃ (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ),
      (∀ n, Y n ⊆ X (k n) ∧ ¬ InIdeal A (Y n)) ∧
      (∃ v : ι → Bool, ∀ i, ∃ N, ∀ n ≥ N, Y n ⊆ side (T i) (v i)) ∧
      (∀ j, ∃ N, ∀ n ≥ N, Y n ∩ F j = ∅) := by
  classical
  let a := hX.natEmbedding {n | ¬ InIdeal A (X n)}
  choose Z hZ hZp hTv hFv using fun n => small_refine_raw hbs hi hu ha (a n).property T F hF
  choose v hv using hTv
  let signs (i : ι) := {n : ℕ | v n i = true}
  obtain ⟨D,_,hDi,w,hw⟩ := homogeneous_thin (hi.trans_le hbs) signs (X := univ) infinite_univ
  let b := hDi.natEmbedding D
  let l (n : ℕ) := (b n).val
  have hli : Function.Injective l := Subtype.val_injective.comp b.injective
  have converge (i : ι) : ∃ N, ∀ n ≥ N, v (l n) i = w i := by
    have hf := (hw i).preimage hli.injOn
    obtain ⟨m,hm⟩ := hf.bddAbove
    refine ⟨m+1,fun n hn => ?_⟩
    by_contra hne
    have hmem : l n ∈ D \ side (signs i) (w i) := by
      refine ⟨(b n).property,?_⟩
      cases hwi : w i <;> cases hvi : v (l n) i <;> simp_all [side, signs]
    exact (show ¬ n ≤ m by omega) (hm hmem)
  obtain ⟨g,hg⟩ := finite_error_cutoff hi (fun i n => Z (l n) \ side (T i) (v (l n) i))
  obtain ⟨d,hd⟩ := finite_error_cutoff hu (fun j n => Z (l n) ∩ F j)
  let Y (n : ℕ) := Z (l n) \ {x | x ≤ max (g n) (d n)}
  let k : ℕ ↪ ℕ := ⟨fun n => (a (l n)).val,Subtype.val_injective.comp (a.injective.comp hli)⟩
  refine ⟨k,Y,fun n => ⟨diff_subset.trans (hZ _),positive_diff (hZp _) (inIdeal_of_finite A (finite_le_nat _))⟩,
    ⟨w,fun i => ?_⟩,fun j => ?_⟩
  · obtain ⟨N,hN⟩ := hg i
    obtain ⟨K,hK⟩ := converge i
    refine ⟨max N K,fun n hn x hx => ?_⟩
    rw [← hK n ((le_max_right _ _).trans hn)]
    by_contra he
    have le := hN n ((le_max_left _ _).trans hn) (hv _ i) x ⟨hx.1,he⟩
    exact hx.2 (le.trans (le_max_left _ _))
  · obtain ⟨N,hN⟩ := hd j
    refine ⟨N,fun n hn => eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
    exact hx.1.2 ((hN n hn (hFv _ j) x ⟨hx.1.1,hx.2⟩).trans (le_max_right _ _))

open Invariants.Cichon

/-- Whole-block splitting, not merely infinitely many individual points on each side. -/
def WholeBlockBank (E : SIndex → Set ℕ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∃ i : SIndex,
    ∀ v : Bool, {n | Set.Ico (k n) (k (n+1)) ⊆ side (E i) v}.Infinite

theorem wholeBlockBank_of_b_eq_s (hbs : boundingNumber = R0.splittingNumber) :
    ∃ E : SIndex → Set ℕ, WholeBlockBank E := by
  classical
  obtain ⟨U,hu,he⟩ := (show boundingNumber ∈ unboundedCardinals from csInf_mem unboundedCardinals_nonempty)
  obtain ⟨S,hs,hg⟩ := R0.exists_minimal_splitting
  have hc : #SIndex = #(U × S) := by
    rw [mk_ord_toType, mk_prod, lift_id, lift_id, he, hg, hbs,
      mul_eq_self aleph0_lt_splittingNumber.le]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let E (i : SIndex)  := MADTheory.blocks (e i).1.val (e i).2.val
  refine ⟨E,fun k hk => ?_⟩
  let g (n : ℕ) := k (n+1)
  have ex : ∃ f ∈ U, ¬ EventuallyLE f (fun n => stop g 0 (2*n+1)) := by
    by_contra! h
    exact hu ⟨_,h⟩
  obtain ⟨f,hf,h⟩ := ex
  obtain ⟨s,hs',hs0,hs1⟩ := hs _ (wide_blocks h)
  obtain ⟨i,hi⟩ := e.surjective (⟨⟨f,hf⟩,⟨s,hs'⟩⟩ : U × S)
  refine ⟨i,fun v => ?_⟩
  have eq : E i = MADTheory.blocks f s := by simp [E,hi]
  rw [eq]
  let t := stop f 0
  have ht : StrictMono t := stop_lt f 0
  have hit (n : ℕ) (hn : g (t n) < t (n+1)) :
      ∀ x ∈ Set.Ico (k (t n)) (k (t n+1)), x ∈ MADTheory.blocks f s ↔ n ∈ s := by
    intro x hx
    have lo : t n ≤ x := (hk.id_le _).trans hx.1
    have up : x < t (n+1) := hx.2.trans hn
    constructor
    · rintro ⟨j,hj,hlo,hup⟩
      have h1 := ht.lt_iff_lt.mp (lo.trans_lt hup)
      have h2 := ht.lt_iff_lt.mp (hlo.trans_lt up)
      rwa [show n = j by omega]
    · exact fun hm => ⟨n,hm,lo,up⟩
  cases v with
  | true =>
    apply (hs0.image ht.injective.injOn).mono
    rintro _ ⟨n,hn,rfl⟩ x hx
    exact (hit n hn.1 x hx).mpr hn.2
  | false =>
    apply (hs1.image ht.injective.injOn).mono
    rintro _ ⟨n,hn,rfl⟩ x hx
    exact fun h' => hn.2 ((hit n hn.1 x hx).mp h')

/-- The common interval construction for all active increasing maps.
The first clause is used for raw conditions; the second is the whole-row version. -/
theorem simultaneous_block_selection {ι : Type} (hc : #ι < boundingNumber)
    (E : SIndex → Set ℕ) (hE : WholeBlockBank E)
    (Q : ι → ℕ → ℕ) (hQ : ∀ q, StrictMono (Q q))
    (Z : Bool → ℕ → Set ℕ) (hZ : ∀ j i, (Z j i).Infinite) :
    ∃ (e : SIndex) (Y : Bool → ℕ → Set ℕ),
      (∀ j i, Y j i ⊆ Z j i ∧ (Y j i).Infinite) ∧
      (∀ q j, (∀ i, AlmostSubset (Z j i) (range (Q q))) →
        AlmostSubset (⋃ i, Y j i) (Q q '' side (E e) j)) ∧
      (∀ q j, (∃ N, ∀ i ≥ N, AlmostSubset (Z j i) (range (Q q))) →
        ∃ N, ∀ i ≥ N, Y j i ⊆ Q q '' side (E e) j) := by
  classical
  have cut (q : ι) (j : Bool) (i : ℕ) : ∃ m : ℕ,
      AlmostSubset (Z j i) (range (Q q)) →
        ∀ x ∈ Z j i \ range (Q q), x ≤ m := by
    by_cases h : AlmostSubset (Z j i) (range (Q q))
    · obtain ⟨m,hm⟩ := h.bddAbove
      exact ⟨m,fun _ _ hx => hm hx⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose c hcut using cut
  let d (q : ι) (n : ℕ) := Q q n + (Finset.range (n+1)).sup (fun i => max (c q false i) (c q true i))
  have hb : ∃ g, ∀ q, EventuallyLE (d q) g := by
    by_contra hn
    have hc' : boundingNumber ≤ #(range d) := csInf_le'
      ⟨range d,fun ⟨g,hg⟩ => hn ⟨g,fun i => hg _ (mem_range_self i)⟩,rfl⟩
    exact hc.not_ge (hc'.trans mk_range_le)
  obtain ⟨g,hg⟩ := hb
  choose p hp hpl using fun j i n => infinite_tail_point (hZ j i) (g n + n + 1)
  let K : ℕ → ℕ := Nat.rec 0 (fun l k =>
    max (k+1) ((Finset.range (l+1)).sup (fun i => max (p false i k) (p true i k)) + 1))
  have hKstep (l : ℕ) : K l < K (l+1) := by
    change K l < max (K l+1) _
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hK : StrictMono K := strictMono_nat_of_lt_succ hKstep
  have hup (l i : ℕ) (j : Bool) (hi : i ≤ l) : p j i (K l) < K (l+1) := by
    have h' : p j i (K l) ≤ max (p false i (K l)) (p true i (K l)) := by
      cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
    have h'' : max (p false i (K l)) (p true i (K l)) ≤
        (Finset.range (l+1)).sup (fun i => max (p false i (K l)) (p true i (K l))) :=
      Finset.le_sup (f := fun i => max (p false i (K l)) (p true i (K l))) (Finset.mem_range.mpr (by omega))
    change _ < max (K l+1) (_+1)
    exact (Nat.lt_succ_of_le (h'.trans h'')).trans_le (le_max_right _ _)
  obtain ⟨e,he⟩ := hE K hK
  let Y (j : Bool) (i : ℕ) := (fun l => p j i (K l)) ''
    {l | i ≤ l ∧ Set.Ico (K l) (K (l+1)) ⊆ side (E e) j}
  have hYi (j : Bool) (i : ℕ) : (Y j i).Infinite := by
    intro hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    obtain ⟨l,hl,hlo⟩ := infinite_tail_point (he j) (max i m + 1)
    have hmem : p j i (K l) ∈ Y j i := ⟨l,⟨by omega,hl⟩,rfl⟩
    have h1 := hm hmem
    have h2 := hpl j i (K l)
    have h3 : l ≤ K l := hK.id_le l
    omega
  have hit (q : ι) : ∃ N, ∀ j i l, N ≤ l → i ≤ l →
      AlmostSubset (Z j i) (range (Q q)) →
      Set.Ico (K l) (K (l+1)) ⊆ side (E e) j →
      p j i (K l) ∈ Q q '' side (E e) j := by
    obtain ⟨N,hN⟩ := hg q
    refine ⟨N,fun j i l hNl hil hsub hs => ?_⟩
    have hk := hK.id_le l
    have hd := hN (K l) (hNl.trans hk)
    have hiK : i ≤ K l := hil.trans hk
    have hmax : c q j i ≤ (Finset.range (K l+1)).sup (fun i => max (c q false i) (c q true i)) := by
      have h' : c q j i ≤ max (c q false i) (c q true i) := by
        cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact h'.trans (Finset.le_sup (f := fun i => max (c q false i) (c q true i)) (Finset.mem_range.mpr (by omega)))
    have hdom : c q j i ≤ g (K l) := by
      apply hmax.trans
      exact (Nat.le_add_left _ _).trans hd
    have hqdom : Q q (K l) ≤ g (K l) := (Nat.le_add_right _ _).trans hd
    have hmem : p j i (K l) ∈ range (Q q) := by
      by_contra hn
      have h' := hcut q j i hsub _ ⟨hp j i (K l),hn⟩
      have h'' := hpl j i (K l)
      omega
    obtain ⟨x,hx⟩ := hmem
    have hlo : K l ≤ x := by
      apply le_of_not_gt
      intro hh
      have he := (hQ q).monotone hh.le
      have he' := hpl j i (K l)
      omega
    have hhi : x < K (l+1) := ((hQ q).id_le x).trans_lt (hx ▸ hup l i j hil)
    exact ⟨x,hs ⟨hlo,hhi⟩,hx⟩
  refine ⟨e,Y,fun j i => ⟨?_,hYi j i⟩,fun q j hsub => ?_,fun q j hsub => ?_⟩
  · rintro _ ⟨l,_,rfl⟩; exact hp j i (K l)
  · obtain ⟨N,hN⟩ := hit q
    let Bad (l : ℕ) := (fun i => p j i (K l)) '' {i | i ≤ l}
    apply ((finite_lt_nat N).biUnion (fun l _ => (finite_le_nat l).image _)).subset
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨l,hl,rfl⟩ := hi
    have hlt : l < N := lt_of_not_ge fun hn => hx' (hN j i l hn hl.1 (hsub i) hl.2)
    exact mem_iUnion₂.mpr ⟨l,hlt,⟨i,hl.1,rfl⟩⟩
  · obtain ⟨N,hN⟩ := hit q
    obtain ⟨M,hM⟩ := hsub
    refine ⟨max N M,fun i hi => ?_⟩
    rintro _ ⟨l,hl,rfl⟩
    exact hN j i l (((le_max_left _ _).trans hi).trans hl.1) hl.1
      (hM i ((le_max_right _ _).trans hi)) hl.2

private theorem positive_source_list {A : Set (Set ℕ)} {X : Set ℕ}
    (ha : ADFamily A) (hX : ¬ InIdeal A X) :
    ∃ Z : ℕ → Set ℕ, (∀ i, Z i ⊆ X ∧ (Z i).Infinite) ∧
      ∀ W : ℕ → Set ℕ, (∀ i, W i ⊆ Z i ∧ (W i).Infinite) → ¬ InIdeal A (⋃ i, W i) := by
  classical
  by_cases h : ∃ B ⊆ X, B.Infinite ∧ B ∈ Orthogonal A
  · obtain ⟨B,hB,hBi,hBo⟩ := h
    refine ⟨fun _ => B,fun _ => ⟨hB,hBi⟩,fun W hW hsmall => ?_⟩
    apply orthogonal_positive (hW 0).2 (fun a ham =>
      (hBo a ham).subset (inter_subset_inter_left _ (hW 0).1))
    exact hsmall.mono (subset_iUnion W 0)
  have htrace : (traces A X).Infinite := by
    intro hf
    exact h (escape_of_small_traces ha hX
      (((le_aleph0_iff_set_countable.mpr hf.countable).trans_lt aleph0_lt_boundingNumber).trans_le
        boundingNumber_le_almostDisjointnessNumber))
  let e := htrace.natEmbedding (traces A X)
  refine ⟨fun i => X ∩ (e i).val,fun i => ⟨inter_subset_left,(e i).property.2⟩,fun W hW hsmall => ?_⟩
  apply (infinite_range_of_injective (f := fun n => (e n).val) (Subtype.val_injective.comp e.injective))
  apply (ideal_traces_finite ha hsmall).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨(e n).property.1,((hW n).2).mono (fun x hx => ⟨mem_iUnion.mpr ⟨n,hx⟩,((hW n).1 hx).2⟩)⟩

/-- Exact raw two-condition selection, with one common splitter for every active map. -/
theorem simultaneous_raw_split {ι : Type} {A : Set (Set ℕ)} (hc : #ι < boundingNumber)
    (ha : ADFamily A) (E : SIndex → Set ℕ) (hE : WholeBlockBank E)
    (Q : ι → ℕ → ℕ) (hQ : ∀ q, StrictMono (Q q))
    (D : Bool → Set ℕ) (hD : ∀ j, ¬ InIdeal A (D j))
    (hactive : ∀ q j, AlmostSubset (D j) (range (Q q))) :
    ∃ e : SIndex, ∃ B : Bool → Set ℕ,
      (∀ j, B j ⊆ D j ∧ ¬ InIdeal A (B j)) ∧
      ∀ q j, AlmostSubset (B j) (Q q '' side (E e) j) := by
  classical
  choose Z hZ hZp using fun j => positive_source_list ha (hD j)
  obtain ⟨e,Y,hY,hraw,_⟩ := simultaneous_block_selection hc E hE Q hQ Z (fun j i => (hZ j i).2)
  let B (j : Bool) := ⋃ i, Y j i
  refine ⟨e,B,fun j => ⟨?_,hZp j _ (hY j)⟩,fun q j => hraw q j (fun i =>
    (almostSubset_of_subset (hZ j i).1).trans (hactive q j))⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact (hZ j i).1 ((hY j i).1 hi)

/-- Whole-row split after the raw escape construction is available.
Precondition that every selected row is positive and the active ranges
hold on all sufficiently late selected rows is explicit. -/
theorem simultaneous_row_split {ι : Type} {A : Set (Set ℕ)} (hc : #ι < boundingNumber)
    (escape : ∀ X : Set ℕ, ¬ InIdeal A X → ∃ B ⊆ X, B.Infinite ∧ B ∈ Orthogonal A)
    (E : SIndex → Set ℕ) (hE : WholeBlockBank E)
    (Q : ι → ℕ → ℕ) (hQ : ∀ q, StrictMono (Q q))
    (D : Bool → ℕ → Set ℕ) (hD : ∀ j i, ¬ InIdeal A (D j i))
    (hactive : ∀ q j, ∃ N, ∀ i ≥ N, AlmostSubset (D j i) (range (Q q))) :
    ∃ e : SIndex, ∃ B : Bool → ℕ → Set ℕ,
      (∀ j i, B j i ⊆ D j i ∧ ¬ InIdeal A (B j i)) ∧
      ∀ q j, ∃ N, ∀ i ≥ N, B j i ⊆ Q q '' side (E e) j := by
  classical
  choose Z hZ hZi hZo using fun j i => escape _ (hD j i)
  obtain ⟨e,Y,hY,_,hrow⟩ := simultaneous_block_selection hc E hE Q hQ Z hZi
  refine ⟨e,Y,fun j i => ⟨(hY j i).1.trans (hZ j i),orthogonal_positive (hY j i).2
    (fun a ha => (hZo j i a ha).subset (inter_subset_inter_left _ (hY j i).1))⟩,fun q j => ?_⟩
  obtain ⟨N,hN⟩ := hactive q j
  exact hrow q j ⟨N,fun i hi => (almostSubset_of_subset (hZ j i)).trans (hN i hi)⟩

#print axioms small_refine_raw
#print axioms small_refine_rows
#print axioms wholeBlockBank_of_b_eq_s
#print axioms simultaneous_block_selection
#print axioms simultaneous_raw_split
#print axioms simultaneous_row_split

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
