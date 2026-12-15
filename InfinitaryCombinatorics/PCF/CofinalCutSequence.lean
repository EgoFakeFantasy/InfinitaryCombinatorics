import InfinitaryCombinatorics.PCF.ContinuousResponses
import InfinitaryCombinatorics.PCF.PcfCutClub

/-!
# Interpolating prescribed cofinal classes of cardinals

A construction for Shelah, Sh:E12, 6.13. At zero and successor stages
we choose an element of the given class, and at limit stages we give
the cofinality bound with the *actual* cofinality of the ordinal index.
The class can be given by a predicate in the larger universe.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L δ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- A cofinal subset of the strict initial segment gives a cofinal
set of cardinals below the cut of exactly that size. -/
theorem ContinuousBelow.cof_le_at (h : ContinuousBelow k) (hg : StrictMono k)
    {i : Point δ} (hi : Order.IsSuccLimit i) (hp : 0 < k i) :
    (k i).ord.cof ≤ Order.cof (Iio i) := by
  obtain ⟨S,hs,ho⟩ := Ordinal.exists_ord_cof_eq (Iio i)
  have he : #S = Order.cof (Iio i) := by
    simpa only [Ordinal.card_type,card_ord] using congrArg Ordinal.card ho
  apply le_trans _ he.le
  refine FactorLimit.cof_le (a := fun x : S => k x.val.val) ⟨hp,?_⟩
  intro ξ hξ
  obtain ⟨j,hj,hl⟩ := h _ hi _ hξ
  obtain ⟨t,ht,hjt⟩ := hs ⟨j,hj⟩
  exact ⟨⟨t,ht⟩,hl.trans_le (hg.monotone hjt),hg t.property⟩

/-- Prescribe a cofinal class at all isolated indices. The same class
is cofinal below the cardinal chosen at each nonzero limit. -/
theorem cofinal_cut_sequence (hL : L.IsSingular) (hr : ρ < L)
    {P : Cardinal.{u} → Prop} (hP : ∀ ξ < L, ∃ ν < L, ξ < ν ∧ P ν) :
    ∃ c : Point L.ord.cof → Cardinal.{u}, StrictMono c ∧ ContinuousBelow c ∧
      (∀ i, ρ < c i ∧ c i < L) ∧ (∀ ξ < L, ∃ i, ξ < c i) ∧
      ∀ i, P (c i) ∨ (Order.IsSuccLimit i ∧ ∀ ξ < c i, ∃ ν < c i, ξ < ν ∧ P ν) := by
  classical
  obtain ⟨S,a,hs,ha,_⟩ := singular_factors hL
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType L.ord.cof).trans hs.symm)
  have hk := isRegular_cof (isSuccLimit_ord hL.aleph0_le)
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  choose! b hb hspec using hP
  let R (i : Point L.ord.cof) (u : Iic i → Cardinal.{u}) := b (max (u ⟨i,mem_Iic.mpr le_rfl⟩) (a (e i)))
  obtain ⟨d,hd,hr',hstep,hcont⟩ := continuous_responses hL.isSuccLimit le_rfl
    (hL.isSuccLimit.succ_lt hr) R (fun i _ h => hb _ (max_lt (h _) (ha.below _)))
  let v (i) := b (max (d i) (a (e i)))
  have hmax (i) := max_lt (hr' i).2 (ha.below (e i))
  have hv (i) : d i < v i := (le_max_left _ _).trans_lt (hspec _ (hmax i)).1
  let c (i) := if Order.IsSuccLimit i then d i else v i
  have hdc (i) : d i ≤ c i := by
    unfold c
    split
    · exact le_rfl
    · exact (hv i).le
  have hcv (i) : c i ≤ v i := by
    unfold c
    split
    · exact (hv i).le
    · exact le_rfl
  have hvc (i j) (h : i < j) : v i < c j := (hstep i j h).trans_le (hdc j)
  have co (i) (hi : Order.IsSuccLimit i) (ξ) (hξ : ξ < c i) : ∃ j < i, ξ < d j := by
    have hei : i ∈ StrictLimitPoints (univ : Set (Point L.ord.cof)) := by
      refine ⟨not_isMin_iff.mp hi.not_isMin,?_⟩
      intro j hj
      obtain ⟨t,hjt,ht⟩ := hi.lt_iff_exists_lt.mp hj
      exact ⟨t,trivial,hjt,ht⟩
    rw [show c i = d i from if_pos hi,hcont _ hei] at hξ
    by_contra! h
    exact hξ.not_ge (ciSup_le' fun x => h x.val x.property)
  refine ⟨c,fun {i j} h => (hcv i).trans_lt (hvc i j h),?_,fun i =>
    ⟨(Order.lt_succ _).trans_le ((hr' i).1.trans (hdc i)),
      (hcv i).trans_lt (hb _ (hmax i))⟩,?_,?_⟩
  · intro i hi ξ hξ
    obtain ⟨j,hj,hlt⟩ := co i hi ξ hξ
    exact ⟨j,hj,hlt.trans_le (hdc j)⟩
  · intro ξ hξ
    obtain ⟨x,hx⟩ := ha.tend _ hξ
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,hj⟩ := exists_gt i
    exact ⟨j,(hx _ le_rfl).trans (((le_max_right _ _).trans_lt
      (hspec _ (hmax i)).1).trans (hvc i j hj))⟩
  intro i
  by_cases hi : Order.IsSuccLimit i
  · refine Or.inr ⟨hi,?_⟩
    intro ξ hξ
    obtain ⟨j,hj,hlt⟩ := co i hi ξ hξ
    exact ⟨v j,hvc j i hj,hlt.trans (hv j),(hspec _ (hmax j)).2⟩
  left
  rw [show c i = v i from if_neg hi]
  exact (hspec _ (hmax i)).2

end InfinitaryCombinatorics.PCF
