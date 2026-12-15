import InfinitaryCombinatorics.PCF.PpClubDichotomy

/-!
# Sparse support obstruction on stationary cuts

Gitik, Schindler and Shelah, Sh:805, Theorem 2.5: the high spectral
witness at a cut must use factors *below that cut*. Make this hypothesis
explicit. Only distinct factor values count towards sparsity. The proof
presses down once, simultaneously on the generator threshold and the
chosen low witness; it does not require closed generators.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {S B C : Set I}
  {δ μ τ : Cardinal.{u}}

/-- Separate the coordinate generators of two labels on any support
which realizes the larger one. -/
theorem Generates.separate_on (hb : Generates a μ B) (hc : Generates a τ C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (ht : τ.IsRegular)
    (hl : μ < τ) (hs : OnSupport a S τ) : ∃ i ∈ S, i ∈ C ∧ i ∉ B := by
  obtain ⟨U,hu,hn,h⟩ := hs
  have hs : U.Small (· ∈ B) := by
    by_contra hk
    exact hl.not_ge (Order.lt_succ_iff.mp ((cofBelow_iff a h _).mp (hb.small U hu hk)))
  have he := hc.eventually_of_tcf hr hp ht h
  by_contra! hh
  apply hn
  apply U.subset_small (U.union_small hs he)
  intro i hi
  by_cases h' : i ∈ C
  · exact Or.inl (hh i hi h')
  exact Or.inr h'

/-- If only few labels lie below any fixed cut, it does not matter how
many coordinate codes realize the same label. This small-codomain
form avoids moving the cofinality to a higher universe. -/
def SparseBelow (a : I → Cardinal.{u}) (δ μ : Cardinal.{u}) : Prop :=
  ∃ (Z : Type u) (f : Z → Cardinal.{u}), #Z < δ ∧ ∀ i, a i < μ → ∃ z, f z = a i

variable {k : Point δ → Cardinal.{u}} {D : Set (Point δ)}

/-- On a stationary set of cuts it is impossible to mark each cut
with a factor below the cut so that after a regressive threshold
no two marks at distinct cuts are equal. -/
theorem SparseBelow.press (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : ∀ j, SparseBelow a δ (k j)) (hD : PcfProject.Stationary D)
    (f : Point δ → Point δ) (x : D → I)
    (hf : ∀ i ∈ D, f i < i) (hx : ∀ i : D, a (x i) < k (f i))
    (hne : ∀ i j : D, f j < i.val → i.val < j.val → a (x i) ≠ a (x j)) : False := by
  have ho : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  obtain ⟨β,T,hT,hstat,hβ⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    (ho.trans_ne hu.ne') (smallInitialSegments_ord_toType_of_isRegular hd) hD (f := f) hf
  obtain ⟨Z,g,hZ,hg⟩ := hs β
  let t (i : T) : D := ⟨i.val,hT i.property⟩
  have hb (i : T) : f (t i) = β := hβ i.property
  choose p hp using fun i : T => hg (x (t i)) ((hx (t i)).trans_eq (congrArg k (hb i)))
  have ne (i j : T) (hl : i < j) : p i ≠ p j := by
    intro he
    exact hne (t i) (t j) (((hb j).trans (hb i).symm).trans_lt (hf _ (t i).property))
      hl ((hp i).symm.trans ((congrArg g he).trans (hp j)))
  have hi : Function.Injective p := by
    intro i j hij
    exact le_antisymm (le_of_not_gt fun h => ne j i h hij.symm)
      (le_of_not_gt fun h => ne i j h hij)
  exact hZ.not_ge (ho.ge.trans ((Order.cof_le (PcfProject.stationary_isCofinal hstat)).trans
    (mk_le_of_injective hi)))

/-- A sparse family seeing the double-successor on each relevant
initial segment obstructs the small-spectrum hypothesis at stationary
many cuts. No bound on 2^δ is assumed. -/
theorem sparse_double_successor (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (h : ContinuousBelow k) (hb : ∀ i, δ < k i)
    (hI : #I ≤ δ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, δ < a i)
    (hs : ∀ j, SparseBelow a δ (k j))
    (hw : ∀ i ∈ D ∩ StrictLimitPoints D,
      OnSupport a {x | a x < k i} (Order.succ (Order.succ (k i))))
    (hstar : ∀ i ∈ D ∩ StrictLimitPoints D,
      ∀ τ, OnSupport (fun j => Order.succ (Order.succ (k j))) (D ∩ Iio i) τ →
        τ ≤ Order.succ (k i)) :
    ¬ PcfProject.Stationary D := by
  classical
  intro hD
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI : Nonempty (Point δ) := ⟨(PcfProject.stationary_nonempty hD).choose⟩
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let E := D ∩ StrictLimitPoints D
  have hc : PcfProject.Stationary E := stationary_inter_isClub hcf hD
    (strictLimitPoints_isClub hcf (PcfProject.stationary_isCofinal hD))
  let Y := Point δ
  let J := I ⊕ (Y ⊕ Y)
  let p : I → J := Sum.inl
  let q : Y → J := Sum.inr ∘ Sum.inl
  let r : Y → J := Sum.inr ∘ Sum.inr
  let b (i : Y) := Order.succ (k i)
  let c (i : Y) := Order.succ (b i)
  let d : J → Cardinal.{u} := Sum.elim a (Sum.elim b c)
  have hJ : #J ≤ δ := by
    have hY : #Y = δ := mk_ord_toType _
    simp only [J, mk_sum, lift_id, hY, add_eq_self hu.le]
    exact (add_le_add hI le_rfl).trans_eq (add_eq_self hu.le)
  have hki (i) := hu.le.trans (hb i).le
  have hc' (i) : (c i).IsRegular := isRegular_succ ((hki i).trans (Order.le_succ _))
  have hreg : ∀ z, (d z).IsRegular := Sum.rec hr
    (Sum.rec (fun i => isRegular_succ (hki i)) hc')
  have hbig : ∀ z, δ < d z := Sum.rec hp
    (Sum.rec (fun i => (hb i).trans (Order.lt_succ _))
      (fun i => (hb i).trans ((Order.lt_succ _).trans (Order.lt_succ _))))
  have hpg (z) := hJ.trans_lt (hbig z)
  obtain ⟨B,hB⟩ := smooth_self hreg hpg
  have err (i : E) : ∃ x, a x < k i.val ∧ p x ∈ B (r i) ∧ p x ∉ B (q i) := by
    have hi := (onSupport_image_local p hreg {x | a x < k i.val}
      (fun x _ => ((mk_set_le _).trans hI).trans_lt (hp x))).mpr (hw i i.property)
    obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := (hB.generates (q i)).separate_on (hB.generates (r i))
      hreg hpg (hc' i) (Order.lt_succ _) hi
    exact ⟨x,hx,hx'⟩
  choose x hx hpos hneg using err
  have cut (i : E) : ∃ j < i.val, a (x i) < k j ∧
      ∀ l ∈ D, j < l → l < i.val → B (r l) ⊆ B (q i) := by
    have hi := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) i.property.2)
    have hm : (k i.val).IsSingular := ⟨hki i,((h.cof_le hg hi
      (aleph0_pos.trans (hu.trans (hb i)))).trans_eq
        (mk_ord_toType _)).trans_lt (hb i) |>.ne⟩
    have H (τ) (ht : OnSupport d (r '' (D ∩ Iio i.val)) τ) : τ ≤ Order.succ (k i.val) :=
      hstar i i.property _ ((onSupport_image_local r hreg (D ∩ Iio i.val)
        (fun l _ => ((mk_set_le _).trans_eq (mk_ord_toType _)).trans_lt (hbig (r l)))).mp ht)
    obtain ⟨ξ,hξ,hsub⟩ := (hB.generates (q i)).tail_of_support hm hreg hpg H
    obtain ⟨j,hj,hl⟩ := h _ hi _ (max_lt hξ (hx i))
    refine ⟨j,hj,(le_max_right _ _).trans_lt hl,fun l hl' hjl hli => ?_⟩
    have hlb := (le_max_left _ _).trans_lt (hl.trans (hg hjl))
    apply (hB.mem_iff hreg hpg).mp
    exact hsub _ (mem_image_of_mem r ⟨hl',hli⟩)
      ((hlb.trans (Order.lt_succ _)).trans (Order.lt_succ _))
      (hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt (hg hli)))
  choose g hlt ha hn using cut
  let f (i : Y) : Point δ := if hi : i ∈ E then g ⟨i,hi⟩ else i
  have eq (i : E) : f i.val = g i := dif_pos i.property
  refine SparseBelow.press hd hu hs hc f x
    (fun i hi => (eq ⟨i,hi⟩).trans_lt (hlt ⟨i,hi⟩))
    (fun i => (ha i).trans_eq (congrArg k (eq i).symm)) ?_
  intro i j hji hij he
  have hs' := hn j _ i.property.1 ((eq j).symm.trans_lt hji) hij (hpos i)
  apply hneg j
  exact hB.transitive _ (p (x j)) (p (x i)) hs' he
    ((hB.generates _).fiber hreg hpg rfl)

/-- Row formulation. The support requirement is only that below-cut
coordinates form a positive set for the witnessing ultrafilter. In
particular it holds for a pp-representation converging to the cut. -/
theorem sparse_double_rows (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (h : ContinuousBelow k) (hb : ∀ i, δ < k i)
    {X : D → Type u} (b : ∀ i : D, X i → Cardinal.{u})
    (hx : ∀ i, #(X i) ≤ δ) (hr : ∀ i j, (b i j).IsRegular) (hp : ∀ i j, δ < b i j)
    (hs : ∀ j, SparseBelow (fun z : Σ i, X i => b z.1 z.2) δ (k j))
    (hw : ∀ i : D, i.val ∈ StrictLimitPoints D →
      OnSupport (b i) {x | b i x < k i.val} (Order.succ (Order.succ (k i.val))))
    (hstar : ∀ i ∈ D ∩ StrictLimitPoints D,
      IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
        Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i))) :
    ¬ PcfProject.Stationary D := by
  let a (z : Σ i, X i) := b z.1 z.2
  have hI : #(Σ i, X i) ≤ δ := by
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hu.le
      ((mk_set_le D).trans_eq (mk_ord_toType _)) (ciSup_le' hx))
  have hreg (z) : (a z).IsRegular := hr z.1 z.2
  refine sparse_double_successor hd hu hg h hb hI hreg (fun z => hp z.1 z.2) hs ?_ ?_
  · intro i hi
    let j : D := ⟨i,hi.1⟩
    exact ((onSupport_image_local (Sigma.mk j : X j → Σ i, X i) hreg _
      (fun x _ => ((mk_set_le _).trans (hx j)).trans_lt (hp _ x))).mpr
        (hw j hi.2)).mono (image_subset_iff.mpr fun _ hy => hy)
  intro i hi τ ht
  exact (hstar i hi).2 ((possible_restrict_iff (a := fun j => Order.succ (Order.succ (k j)))
    (fun j => isRegular_succ ((hu.trans (hb j)).le.trans (Order.le_succ _))) _).mpr ht)

/-- The remark after Theorem 2.5: below the δ-th aleph, sparsity
is automatic. No sparse array, or even the pp witnesses, is input. -/
theorem sparse_double_aleph (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (h : ContinuousBelow k) (hb : ∀ i, δ < k i)
    (he : ∀ i, k i < ℵ_ δ.ord)
    (hw : ∀ i ∈ D ∩ StrictLimitPoints D, Order.succ (k i) < pseudopower (k i))
    (hstar : ∀ i ∈ D ∩ StrictLimitPoints D,
      ∀ τ, OnSupport (fun j => Order.succ (Order.succ (k j))) (D ∩ Iio i) τ →
        τ ≤ Order.succ (k i)) :
    ¬ PcfProject.Stationary D := by
  let c (i : Point δ) := ℵ_ (Ordinal.ToType.mk.symm i).val
  let Y := {i | δ < c i ∧ (c i).IsRegular}
  let b (i : Y) := c i.val
  have hr (i : Y) : (b i).IsRegular := i.property.2
  refine sparse_double_successor hd hu hg h hb
    ((mk_set_le Y).trans_eq (mk_ord_toType _)) hr (fun i => i.property.1) ?_ ?_ hstar
  · intro j
    obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr (hu.trans (hb j)).le
    refine ⟨α.ToType,fun i => ℵ_ (Ordinal.ToType.mk.symm i).val,(mk_toType _).trans_lt
      (lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt (he j)))),fun i hi => ?_⟩
    have hl : (Ordinal.ToType.mk.symm i.val).val < α := aleph_lt_aleph.mp (hi.trans_eq hα.symm)
    exact ⟨Ordinal.ToType.mk ⟨_,hl⟩,by simp only [OrderIso.symm_apply_apply]; rfl⟩
  intro i hi
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi.2)
  have hcf := (h.cof_le hg hl (aleph0_pos.trans (hu.trans (hb i)))).trans_eq (mk_ord_toType _)
  have hm : (k i).IsSingular := ⟨(hu.trans (hb i)).le,(hcf.trans_lt (hb i)).ne⟩
  obtain ⟨Z,f,hZ,hf,hb',ht,hp⟩ := pp_probe hm (hb i)
  have incl (z : Z) : ∃ y, f z = b y := by
    obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr (hf z).aleph0_le
    let j : Point δ := Ordinal.ToType.mk ⟨β,
      aleph_lt_aleph.mp (hβ.trans_lt ((ht z).trans (he i)))⟩
    have hje : c j = f z := by simp only [j,c,OrderIso.symm_apply_apply,hβ]
    exact ⟨⟨j,(hb' z).trans_eq hje.symm,hje.symm ▸ hf z⟩,hje.symm⟩
  choose g hg' using incl
  exact (hp.transfer hr g hg' (fun z => ((hZ.trans hcf).trans_lt (hb' z)))
    (hw i hi) _ (hb i)).mono fun _ h' => h'.2

end InfinitaryCombinatorics.PCF
