import InfinitaryCombinatorics.PCF.SparseReading
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# Support-dependent comparison indices and shared tail rows

An increasing scale on the whole product modulo bounded labels
is not needed. One row per small-cofinality limit suffices if on
each small support, all sufficiently late terms dominate modulo
bounded labels there. The comparison index may vary with support.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ θ ν δ : Cardinal.{u}}

/-- No global scale, progressivity, or eventual increase is required.
One and the same sequence must serve every small support. -/
def SparseTail (a : I → Cardinal.{u}) (δ ν : Cardinal.{u})
    (d : Point (Order.succ ν) → Section a) : Prop :=
  ∀ S : Set I, #S < δ → ∀ v : Section a,
    ∃ k, ∀ t, k < t → ∃ ξ < ν, ∀ i ∈ S, ξ < a i → a i < ν → v i < d t i

/-- The ordinal label used for descent is the actual supremum,
not the row length: ν and ν⁺ may both need a row of length ν⁺. -/
noncomputable def supportTop (a : I → Cardinal.{u}) (S : Set I) : Cardinal.{u} :=
  ⨆ i : S, a i.val

theorem le_supportTop {S : Set I} {i} (hi : i ∈ S) : a i ≤ supportTop a S :=
  le_ciSup Cardinal.bddAbove_of_small (⟨i,hi⟩ : S)

theorem supportTop_le {S : Set I} (h : ∀ i ∈ S, a i ≤ ν) : supportTop a S ≤ ν :=
  ciSup_le' fun i => h i.val i.property

theorem supportTop_limit (hr : ∀ i, (a i).IsRegular)
    {S : Set I} (hs : S.Nonempty) (hn : ¬ (supportTop a S).IsRegular) :
    FactorLimit (fun i : S => a i.val) (supportTop a S) := by
  have hp : 0 < supportTop a S :=
    (aleph0_pos.trans_le (hr _).aleph0_le).trans_le (le_supportTop hs.choose_spec)
  refine ⟨hp,fun ξ hξ => ?_⟩
  by_contra! h
  apply hξ.not_ge
  refine supportTop_le fun i hi => le_of_not_gt fun he => ?_
  exact hn (((le_supportTop hi).antisymm (h ⟨i,hi⟩ he)) ▸ hr i)

private theorem shared_row (hr : ∀ i, (a i).IsRegular)
    (hu : ℵ₀ < δ)
    (htail : ν.IsSingular → ν.ord.cof < δ → δ < ν →
      ∃ d, SparseTail a δ ν d) (hν : δ < ν) :
    ∃ κ, κ.IsRegular ∧ δ < κ ∧ κ ≤ Order.succ ν ∧
    ∃ d : Point κ → Section a, ∀ S : Set I, S.Nonempty → #S < δ → supportTop a S = ν →
      ∀ v : Section a, ∃ k, ∀ t, k < t →
        let T := S ∩ {i | d t i ≤ v i}
        T.Nonempty → supportTop a T < ν := by
  classical
  by_cases h : ν.IsRegular
  · let liftTo (i : I) (u : Point ν) : Point (a i) :=
      if he : a i = ν then he.symm ▸ u else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
    let put (t : Point ν) : Section a := fun i => liftTo i t
    refine ⟨ν,h,hν,Order.le_succ _,put,?_⟩
    intro S _ hs he v
    let R := {i : S | a i.val = ν}
    let g (i : R) : Point ν := (show a i.val.val = ν from i.property) ▸ v i.val.val
    obtain ⟨k,hk⟩ := strict_bound h ((mk_set_le R).trans_lt (hs.trans hν)) g
    refine ⟨k,?_⟩
    intro t ht T _
    apply iSup_lt_of_lt_cof_ord ((mk_le_mk_of_subset inter_subset_left).trans_lt
      ((hs.trans hν).trans_eq h.cof_ord.symm))
    intro i
    apply lt_of_le_of_ne ((le_supportTop i.property.1).trans_eq he)
    intro hi
    have hle : liftTo i.val t ≤ v i.val := i.property.2
    have hh := (hk ⟨⟨i.val,i.property.1⟩,hi⟩).trans ht
    have move {α β : Cardinal.{u}} (e : α = β) (w : Point β) (z : Point α) :
        (e.symm ▸ w : Point α) ≤ z → w ≤ (e ▸ z : Point β) := by
      subst β
      exact id
    simp only [liftTo,dif_pos hi] at hle
    exact hh.not_ge (move hi t (v i.val) hle)
  have hm : ν.IsSingular := ⟨(hu.trans hν).le,fun he => h ⟨(hu.trans hν).le,he.ge⟩⟩
  by_cases hcf : ν.ord.cof < δ
  · obtain ⟨d,hd⟩ := htail hm hcf hν
    refine ⟨_,isRegular_succ hm.aleph0_le,hν.trans (Order.lt_succ _),le_rfl,d,?_⟩
    intro S _ hs he v
    obtain ⟨k,hk⟩ := hd S hs v
    refine ⟨k,?_⟩
    intro t ht T _
    obtain ⟨ξ,hξ,hb⟩ := hk _ ht
    refine lt_of_le_of_lt (supportTop_le ?_) hξ
    intro i hi
    apply le_of_not_gt
    intro hi'
    have hlt := lt_of_le_of_ne ((le_supportTop hi.1).trans_eq he)
      (fun he => h (he ▸ hr i))
    exact (hb i hi.1 hi' hlt).not_ge hi.2
  refine ⟨_,isRegular_succ hm.aleph0_le,hν.trans (Order.lt_succ _),le_rfl,
    fun _ i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩,?_⟩
  intro S hS hs he
  subst ν
  exact (hcf ((supportTop_limit hr hS h).cof_le.trans_lt hs)).elim

/-- Only the small-cofinality singular accumulation levels demand
genuine tail rows. Shared comparison rows do not need a common rank
bound across different supports. -/
theorem adaptive_of_sparse_tails (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hx : δ < μ)
    (ha : ∀ i, δ < a i) (hb : ∀ i, a i ≤ μ)
    (htail : ∀ ν ≤ μ, ν.IsSingular → ν.ord.cof < δ → δ < ν →
      ∃ d, SparseTail a δ ν d) :
    ∃ V : Set (Section a), #V ≤ Order.succ μ ∧ AdaptiveCuts a δ V := by
  classical
  let X := Option (Point μ)
  let val : X → Cardinal.{u}
    | none => μ
    | some z => max (Order.succ δ) (Ordinal.ToType.mk.symm z).val.card
  have bounds (x) : δ < val x ∧ val x ≤ μ := by
    cases x with
    | none => exact ⟨hx,le_rfl⟩
    | some z => exact ⟨(Order.lt_succ _).trans_le (le_max_left _ _),
        max_le (Order.succ_le_iff.mpr hx) (lt_ord.mp (Ordinal.ToType.mk.symm z).property).le⟩
  have key (S : Set I) : ∃ x, S.Nonempty → supportTop a S = val x := by
    by_cases hn : S.Nonempty
    · have hl := (ha _).trans_le (le_supportTop (a := a) hn.choose_spec)
      rcases (supportTop_le (S := S) fun i _ => hb i).eq_or_lt with he | hlt
      · exact ⟨none,fun _ => he⟩
      refine ⟨some (Ordinal.ToType.mk ⟨(supportTop a S).ord,ord_lt_ord.mpr hlt⟩),?_⟩
      intro _
      simp only [val,OrderIso.symm_apply_apply,card_ord,max_eq_right (Order.succ_le_iff.mpr hl)]
    exact ⟨none,fun h => (hn h).elim⟩
  choose p hp using key
  choose b hreg hlt hle d hs using fun x =>
    shared_row hr hu (htail _ (bounds x).2) (bounds x).1
  have h : LocalCutReading a b p d δ := by
    refine ⟨supportTop a,fun S hn hS v => ?_⟩
    obtain ⟨k,hk⟩ := hs (p S) S hn hS (hp S hn) v
    exact ⟨k,fun t ht ht' => (hk t ht ht').trans_eq (hp S hn).symm⟩
  have hm := (hu.trans hx).le
  refine h.adaptive hr hd hu ha hreg hlt (hm.trans (Order.le_succ _)) univ ?_
    (fun x _ => (hle x).trans (Order.succ_le_succ (bounds x).2)) (fun _ _ _ => mem_univ _)
  simp only [mk_univ,X,mk_option,mk_ord_toType,add_one_eq hm]
  exact Order.le_succ _

/-- A sufficient condition for single-block covering at an arbitrary
base, including aleph fixed points. This is not a claim that separate
scales on each small support already give a shared row. -/
theorem cover_of_sparse_tails [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (ht : ℵ₀ ≤ θ) (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (htail : ∀ ν ≤ μ, ν.IsSingular → ν.ord.cof ≤ θ → Order.succ θ < ν →
      ∃ d, SparseTail a (Order.succ θ) ν d) :
    CoverBound (Point μ) θ θ 2 (Order.succ μ) := by
  let i := Classical.arbitrary I
  have hx := (ha i).trans_le (hb i)
  obtain ⟨V,hV,h⟩ := adaptive_of_sparse_tails hr (isRegular_succ ht)
    (ht.trans_lt (Order.lt_succ _)) hx ha hb
    (fun _ hν hs hc => htail _ hν hs (Order.lt_succ_iff.mp hc))
  exact h.sparse_cover hr ht ((Order.lt_succ _).trans hx) ha hb hall hV
    ((Order.lt_succ _).trans (hx.trans (Order.lt_succ _)))

end InfinitaryCombinatorics.PCF
