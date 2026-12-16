import InfinitaryCombinatorics.PCF.CompleteProjection
import InfinitaryCombinatorics.PCF.GammaInaccessibility

/-!
# Size reduction for complete PCF spectra

Eisworth, *The Pseudopower Dichotomy*, Theorem 2.2.1. We replace the
internal-reflection argument by an adaptive projection. At each step,
cover each residual support by generators from its own complete spectrum.
A failed comparison leaves a support below the current threshold. Thus
every coordinate sees a successful comparison after finitely many steps.
The continuous-cut argument on the visited rows then preserves the given
cofinality without requiring the whole spectrum to be progressive.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X R Y : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {δ σ τ : Cardinal.{u}}

/-- Supports remaining after the comparisons in the history, which is
stored in reverse chronological order. -/
private def residuals (S : R → Set I) (D : Set I → Set X) (bad : Y → X → Set I) :
    List Y → Set (Set I)
  | [] => range S
  | p :: l => ⋃ T : residuals S D bad l, (fun x => T.val ∩ bad p x) '' D T.val

private theorem residuals_spec (S : R → Set I) (D : Set I → Set X)
    (bad : Y → X → Set I) (hk : ℵ₀ ≤ #R) (hd : ∀ T, #(D T) ≤ #R) (l : List Y) :
    #(residuals S D bad l) ≤ #R ∧
      ∀ T ∈ residuals S D bad l, ∃ r, T ⊆ S r := by
  induction l with
  | nil =>
    refine ⟨mk_range_le,?_⟩
    rintro _ ⟨r,rfl⟩
    exact ⟨r,Subset.rfl⟩
  | cons p l ih =>
    rw [residuals]
    refine ⟨union_size hk ih.1 (fun _ => mk_image_le.trans (hd _)),?_⟩
    intro Z hZ
    obtain ⟨T,x,_,rfl⟩ := mem_iUnion.mp hZ
    obtain ⟨r,hr⟩ := ih.2 T.val T.property
    exact ⟨r,inter_subset_left.trans hr⟩

private theorem projection_rows (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ x, Possible a (b x)) (B : X → Set I)
    (ht : ∀ x, HasTrueCofinality (frame a ((belowIdeal a (b x)).localize (· ∈ (B x))))
      (length (b x))) :
    ∃ (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a),
      ∀ v : Section a × Section b, ∀ x, rank v.1 x < v.2 x →
        (belowIdeal a (b x)).Small (fun i => ¬ v.1 i < f x (v.2 x) i ∧ i ∈ B x) := by
  classical
  let s := fun x => (strict_scale_of_tcf hr (ht x) (hp x).1).some
  choose rank h using fun (v : Section a) x => (s x).cofinal v
  refine ⟨rank,fun x => (s x).seq,?_⟩
  intro v x hx
  let K := (belowIdeal a (b x)).localize (· ∈ (B x))
  have he := (frame a K).eventuallyLe_eventuallyPointwiseLt_trans (h v.1 x)
    ((s x).increasing hx)
  exact K.eventually_mono he fun _ hi => lt_of_not_ge hi.2

/-- A complete cofinality on a threshold-small support lies below that
threshold; no regularity assumption on the completeness parameter. -/
theorem CompleteOn.lt_of_small {T : Set I} {ν : Cardinal.{u}}
    (h : CompleteOn a T σ τ) (hr : ∀ i, (a i).IsRegular)
    (hs : (belowIdeal a ν).Small (· ∈ T)) : τ < ν := by
  have hv := (completePossible_restrict_iff hr T).mpr h
  obtain ⟨U,hU,hn,htcf⟩ := (possible_restrict_iff hr T).mp (hv.possible (fun _ => hr _))
  exact (cofBelow_iff a htcf _).mp (hs U hU hn)

/-- Fix <σ labels on each piece, *before* choosing an original support T,
a completeness ρ or a cofinality θ represented on T. A retained family D
still sees at least θ whenever for each i ∈ T it keeps the labels ≥ a(i)
of some piece covering i. This allows deleting a different low part in
each row, rather than requiring all the rows of a subcover intact. -/
theorem simultaneous_size_reduction_on [Nonempty I]
    (hr : ∀ i, (a i).IsRegular) (hs : σ.IsRegular)
    (S : R → Set I) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hsr : σ ≤ #R) (hk : #R < δ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}) (L : R → Set X),
      (∀ x, Possible a (b x)) ∧
      (∀ r, #(L r) < σ ∧ ∀ x ∈ L r, CompleteOn a (S r) σ (b x)) ∧
      ∀ D ⊆ ⋃ r, L r, ∀ (T : Set I) (ρ θ : Cardinal.{u}), CompleteOn a T ρ θ →
        (∀ i ∈ T, ∃ r, i ∈ S r ∧ ∀ x ∈ L r, a i ≤ b x → x ∈ D) →
        ∃ ν ≥ θ, CompletePossible (fun x : D => b x.val) ρ ν := by
  classical
  obtain ⟨τ,_,hle,_⟩ := support_maximum hr (fun j => hi.trans (ha j))
    (univ_nonempty : (univ : Set I).Nonempty)
  have hp (j) := hi.trans (ha j)
  have hR := hs.aleph0_le.trans hsr
  obtain ⟨b,B,he,hB⟩ := progressive_enumeration hr hp
  have hb (x) : Possible a (b x) := (he _).mpr (mem_range_self x)
  obtain ⟨rank,f,hf⟩ := projection_rows hr hb B (fun x => (hB x).2.2)
  choose D hD hd' hsub using fun T : Set I => complete_cover hr hp hs
    (fun x => (hB x).1) T (fun ν h => (he ν).mp (h.completePossible.possible hr))
  let bad (p : Section a × Section b) (x : Set I) :=
    {j | ¬ p.1 j < f x (p.2 x) j ∧ j ∈ B x}
  let rem := residuals S D bad
  let C := fun l => ⋃ T : rem l, D T.val
  have hsize (T) := (hD T).le.trans hsr
  have hC (l) : #(C l) ≤ #R :=
    union_size hR (residuals_spec S D bad hR hsize l).1 (fun _ => hsize _)
  have hX (x) : δ < b x := by
    obtain ⟨i,hi⟩ := (hb x).lower hr
    exact (ha i).trans_le hi
  obtain ⟨v,hv,hsim⟩ := simultaneous_projection_on hr (fun x => (hb x).1) hd hu hi ha
    hX rank f C (fun l => (hC l).trans_lt hk)
  let P (T : Set I) (V : Set (Set I)) := #V < σ ∧ V ⊆ visited C v ∧
    (∀ x ∈ V, CompleteOn a T σ (b x)) ∧
    ∀ j ∈ T, ∃ n, ∃ x ∈ C (pastPairs v n), x ∈ V ∧ a j ≤ b x ∧
      (v n).1 j < f x ((v n).2 x) j
  -- The branching is <σ, and the labels strictly decrease down a branch.
  -- Well-founded induction also gives *finite* rows when σ is countable.
  have tree (ν : Cardinal.{u}) : ∀ n, ∀ T ∈ rem (pastPairs v n),
      (belowIdeal a ν).Small (· ∈ T) → ∃ V, P T V := by
    induction ν using Cardinal.lt_wf.induction with
    | ind ν ih =>
      intro n T hT ht'
      let Z (x : D T) := T ∩ bad (v n) x.val
      have next (x : D T) : ∃ V, P (Z x) V := by
        apply ih (b x.val) ((hd' _ _ x.property).lt_of_small hr ht') (n+1)
        · rw [pastPairs]
          exact mem_iUnion.mpr ⟨⟨T,hT⟩,x.val,x.property,rfl⟩
        exact (belowIdeal a _).subset_small (hf _ _ (hv n x.val)) (fun _ h => h.2)
      choose V hV using next
      have hmem (x) (hx : x ∈ D T) : x ∈ C (pastPairs v n) :=
        mem_iUnion.mpr ⟨⟨T,hT⟩,hx⟩
      have hcount : #(⋃ x, V x) < σ := mk_iUnion_le_sum_mk.trans_lt
        (sum_lt_of_isRegular hs (hD T) fun x => (hV x).1)
      refine ⟨D T ∪ ⋃ x, V x,(mk_union_le _ _).trans_lt
        (add_lt_of_lt hs.aleph0_le (hD T) hcount),?_,?_,?_⟩
      · exact union_subset (fun x hx => mem_iUnion.mpr ⟨n,hmem x hx⟩)
          (iUnion_subset fun x => (hV x).2.1)
      · intro y hy
        rcases hy with hy | hy
        · exact hd' T y hy
        obtain ⟨x,hx⟩ := mem_iUnion.mp hy
        exact ((hV x).2.2.1 _ hx).mono inter_subset_left
      · intro j hj
        obtain ⟨x,hx,hjx⟩ := mem_iUnion₂.mp (hsub T hj)
        by_cases h : (v n).1 j < f x ((v n).2 x) j
        · exact ⟨n,x,hmem x hx,Or.inl hx,Order.lt_succ_iff.mp
            ((CompleteOn.coordinate (σ := σ) hr hjx).lt_of_small hr (hB x).1.small),h⟩
        obtain ⟨m,y,hy,hv',hle⟩ := (hV ⟨x,hx⟩).2.2.2 j ⟨hj,h,hjx⟩
        exact ⟨m,y,hy,Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,hv'⟩),hle⟩
  have init (r) : ∃ V, P (S r) V := by
    apply tree (Order.succ τ) 0 _ (mem_range_self r)
    intro U hU _
    obtain ⟨ν,_,htcf⟩ := ultra_tcf_indexed hr hU
    exact (cofBelow_iff a htcf _).mpr (Order.lt_succ_iff.mpr (hle ν ⟨U,hU,hU.isProper,htcf⟩))
  choose L hL using init
  refine ⟨_,b,L,hb,fun r => ⟨(hL r).1,(hL r).2.2.1⟩,?_⟩
  intro A hA T ρ θ ht hU
  apply hsim A (hA.trans (iUnion_subset fun r => (hL r).2.1)) T ρ θ ht
  intro i
  obtain ⟨r,hir,hcut⟩ := hU i.val i.property
  obtain ⟨n,x,hx,hl,hax,hcmp⟩ := (hL r).2.2.2 i.val hir
  exact ⟨n,x,hx,hcut x hl hax,hcmp⟩

/-- Simultaneous version of size reduction with a spare regular cardinal.
Choose <σ labels per piece once and for all. **Every** subcover still
represents the maximum at the original completeness ρ, even for ρ > σ.
The label sets need not be pairwise disjoint. -/
theorem simultaneous_size_reduction {ρ : Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hs : σ.IsRegular)
    (ht : CompletePossible a ρ τ) (hm : ∀ ν, Possible a ν → ν ≤ τ)
    (S : R → Set I) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hsr : σ ≤ #R) (hk : #R < δ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}) (L : R → Set X),
      (∀ x, Possible a (b x)) ∧
      (∀ r, #(L r) < σ ∧ ∀ x ∈ L r, CompleteOn a (S r) σ (b x)) ∧
      ∀ U : Set R, (∀ i, ∃ r ∈ U, i ∈ S r) →
        let d := fun x : (⋃ r ∈ U, L r) => b x.val
        CompletePossible d ρ τ ∧ IsGreatest {ν | Possible d ν} τ := by
  classical
  obtain ⟨i,_⟩ := (ht.possible hr).lower hr
  haveI : Nonempty I := ⟨i⟩
  obtain ⟨X,b,L,hb,hL,hsim⟩ := simultaneous_size_reduction_on hr hs S hd hu hi ha hsr hk
  refine ⟨X,b,L,hb,hL,?_⟩
  intro U hU
  let A := ⋃ r ∈ U, L r
  have hA : A ⊆ ⋃ r, L r := iUnion₂_subset fun r _ => subset_iUnion L r
  have hT : CompleteOn a univ ρ τ := by
    obtain ⟨ht,J,hJ,hc,hh⟩ := ht
    exact ⟨ht,J,hJ,hc,J.eventually_of_forall (fun i => mem_univ i),hh⟩
  obtain ⟨ν,hν,hw⟩ := hsim A hA univ ρ τ hT (fun i _ => by
    obtain ⟨r,hru,hir⟩ := hU i
    exact ⟨r,hir,fun _ hx _ => mem_iUnion₂.mpr ⟨r,hru,hx⟩⟩)
  have hsize := (mk_le_mk_of_subset hA).trans
    (union_size (hs.aleph0_le.trans hsr) (le_refl #R) fun r => (hL r).1.le.trans hsr)
  have hle (ζ) (hz : Possible (fun x : A => b x.val) ζ) : ζ ≤ τ :=
    hm ζ (possible_of_possible hr (fun j => hsize.trans_lt (hk.trans (ha j)))
      (fun x => hb x.val) hz)
  have hv' := hw.possible fun x => (hb x.val).1
  obtain rfl := le_antisymm hν (hle _ hv')
  exact ⟨hw,hv',fun _ => hle _⟩

/-- Reduction in the presence of a spare regular cardinal. No
distinctness of the labels of the original product is assumed. -/
theorem complete_size_reduction_aux (hr : ∀ i, (a i).IsRegular) (hs : σ.IsRegular)
    (ht : CompletePossible a σ τ) (hm : ∀ ν, Possible a ν → ν ≤ τ)
    (S : R → Set I) (hc : ∀ i, ∃ r, i ∈ S r)
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i)
    (hsr : σ ≤ #R) (hk : #R < δ) :
    ∃ (Y : Type u) (d : Y → Cardinal.{u}), #Y ≤ #R ∧
      (∀ y, ∃ r, CompleteOn a (S r) σ (d y)) ∧ CompletePossible d σ τ := by
  obtain ⟨X,b,L,_,hL,h⟩ := simultaneous_size_reduction hr hs ht hm S hd hu hi ha hsr hk
  have hsize : #(⋃ r ∈ (univ : Set R), L r) ≤ #R := by
    simp only [mem_univ,iUnion_true]
    exact union_size (hs.aleph0_le.trans hsr) le_rfl fun r => (hL r).1.le.trans hsr
  refine ⟨_,_,hsize,?_,(h univ (fun i => by
    obtain ⟨r,hi⟩ := hc i
    exact ⟨r,mem_univ _,hi⟩)).1⟩
  intro x
  obtain ⟨r,_,hx⟩ := mem_iUnion₂.mp x.property
  exact ⟨r,(hL r).2 _ hx⟩

private theorem reduction_labels (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (ht : CompletePossible a σ τ) (hm : ∀ ν, Possible a ν → ν ≤ τ)
    (S : R → Set I) (hc : ∀ i, ∃ r, i ∈ S r) (hex : ∀ r, ¬ CompleteOn a (S r) σ τ) :
    ∃ (Y : Type u) (d : Y → Cardinal.{u}), #Y ≤ min #I #R ∧
      (∀ y, ∃ r, CompleteOn a (S r) σ (d y)) ∧ CompletePossible d σ τ := by
  rcases le_or_gt #I #R with h | h
  · refine ⟨I,a,le_min le_rfl h,?_,ht⟩
    intro i
    obtain ⟨r,hi⟩ := hc i
    exact ⟨r,CompleteOn.coordinate hr hi⟩
  obtain ⟨hτ,J,hj,hjσ,hJ⟩ := ht
  have hsr : σ ≤ #R := by
    by_contra! hlt
    apply hj
    refine J.subset_small (hjσ hlt S ?_) fun i _ => mem_iUnion.mpr (hc i)
    intro r
    by_contra hn
    have hk := (J.localize_isProper_iff (· ∈ (S r))).mpr hn
    obtain ⟨s⟩ := strict_scale_of_tcf hr hJ hτ
    exact hex r ⟨hτ,_,hk,complete_localize hjσ (S r),
      J.subset_small J.empty_small (fun _ h' => h'.1 h'.2),
      tcf_of_scale _ hτ ((s.withLargerIdeal _ (J.le_localize _)).toScale hk)⟩
  let δ := Order.succ #I
  have hu := (hs.aleph0_le.trans hsr).trans_lt h
  have hd : δ.IsRegular := isRegular_succ hu.le
  have hi : #I < δ := Order.lt_succ _
  let T := {i | δ < a i}
  have he : J.Eventually (· ∈ T) := by
    have hle := below_le_of_directed (directed_of_tcf hr hτ hJ le_rfl)
    apply J.subset_small (hle _ (low_labels hr hp τ))
    intro i hi'
    have ha := hm _ (possible_coordinate a hr i)
    refine ⟨(le_of_not_gt hi').trans ((Order.le_succ δ).trans (Order.le_succ _)),?_⟩
    obtain ⟨r,hr'⟩ := hc i
    exact ha.lt_of_ne fun h' => hex r (h' ▸ CompleteOn.coordinate hr hr')
  obtain ⟨hk,hk'⟩ := restrict_tcf hr hj hτ hJ he
  let a' := fun i : T => a i.val
  have hr' (i : T) : (a' i).IsRegular := hr _
  have ht' : CompletePossible a' σ τ := ⟨hτ,_,hk,complete_restrict hjσ T,hk'⟩
  have hm' (ν) (hv : Possible a' ν) : ν ≤ τ :=
    hm ν (possible_of_possible hr (fun i => (mk_set_le T).trans_lt (hp i))
      (fun i : T => possible_coordinate a hr i.val) hv)
  let S' (r) := {i : T | i.val ∈ S r}
  obtain ⟨Y,d,hy,hd',htd⟩ := complete_size_reduction_aux hr' hs ht' hm'
    S' (fun i => hc i.val) hd ((aleph_one_le_iff.mpr hu).trans_lt hi)
    ((mk_set_le T).trans_lt hi) (fun i => i.property) hsr (h.trans hi)
  refine ⟨Y,d,le_min (hy.trans h.le) hy,?_,htd⟩
  intro y
  obtain ⟨r,hyr⟩ := hd' y
  let p : S' r → S r := fun i => ⟨i.val.val,i.property⟩
  refine ⟨r,(completePossible_restrict_iff hr (S r)).mp ?_⟩
  apply ((completePossible_restrict_iff hr' (S' r)).mpr hyr).map p (fun _ => rfl)
    (fun i => hr i.val)
  intro i
  exact (mk_subtype_le _).trans_lt ((mk_set_le _).trans_lt ((mk_set_le T).trans_lt (hp _)))

/-- Size reduction, Eisworth 2.2.1. If the maximum τ of the ordinary
spectrum belongs to the σ-complete spectrum of the union but not of
any one piece, a set of at most |R| labels drawn from the σ-complete
spectra of those pieces still represents τ with a σ-complete ideal.
Its ordinary maximum is exactly τ. -/
theorem complete_size_reduction (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (ht : CompletePossible a σ τ) (hm : ∀ ν, Possible a ν → ν ≤ τ)
    (S : R → Set I) (hc : ∀ i, ∃ r, i ∈ S r) (hex : ∀ r, ¬ CompleteOn a (S r) σ τ) :
    ∃ (Y : Type u) (d : Y → Cardinal.{u}), #Y ≤ #R ∧ Function.Injective d ∧
      (∀ y, ∃ r, CompleteOn a (S r) σ (d y)) ∧ CompletePossible d σ τ ∧
      IsGreatest {ν | Possible d ν} τ := by
  obtain ⟨X,b,hX,hb,htb⟩ := reduction_labels hr hp hs ht hm S hc hex
  have hba (x : X) : Possible a (b x) := by
    obtain ⟨_,hx⟩ := hb x
    exact hx.completePossible.possible hr
  have hx := hX.trans (min_le_left _ _)
  have hp' (x : X) : #X < b x := by
    obtain ⟨i,hi⟩ := (hba x).lower hr
    exact (hx.trans_lt (hp i)).trans_le hi
  obtain ⟨Y,d,hy,hi,he,htd⟩ := htb.distinct (fun x => (hba x).1) hp'
  have rep (y : Y) : ∃ r, CompleteOn a (S r) σ (d y) := by
    obtain ⟨x,hx'⟩ := show d y ∈ range b from he ▸ mem_range_self y
    exact hx' ▸ hb x
  have hda (y : Y) : Possible a (d y) := by
    obtain ⟨_,hy'⟩ := rep y
    exact hy'.completePossible.possible hr
  exact ⟨Y,d,hy.trans (hX.trans (min_le_right _ _)),hi,rep,htd,
    htd.possible (fun y => (hda y).1),fun ν hv => hm ν
      (possible_of_possible hr (fun i => (hy.trans hx).trans_lt (hp i)) hda hv)⟩

end InfinitaryCombinatorics.PCF
