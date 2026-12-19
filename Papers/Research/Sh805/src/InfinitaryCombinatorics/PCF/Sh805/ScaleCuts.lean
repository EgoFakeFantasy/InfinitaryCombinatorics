import InfinitaryCombinatorics.PCF.LocalExact
import InfinitaryCombinatorics.PCF.Sh805.SplitLaws

/-!
# Proper-law cuts on prescribed scales

The target point stays on the given scale. The endpoint is tested against
all functions below it, not merely against a cofinal list of constants.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
open OrdinalProduct
universe u

section ScaleCut

variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- Exactness concerns every actual row below z, not a replacement product. -/
def ScaleCut (J : Ideal I) (s : Point τ → Section A) (z : Point τ) (g : I → Ordinal.{u}) : Prop :=
  ExactUpper J (fun x : Iio z => ordinalRows s x.val) g

theorem RowScale.ord_inc (p : RowScale J s) : OrdinalProduct.Increasing J (ordinalRows s) :=
  fun _ _ h => J.eventually_mono (p.inc h) fun _ h' => ordinalRows_lt_iff.mpr h'

theorem ScaleCut.bound (h : ScaleCut J s z g) (p : RowScale J s) [Nonempty (Iio z)] :
    J.Eventually fun i => (g i).cof < A i :=
  J.eventually_mono (ExactUpper.least h |>.2 (ordinalRows s z)
    fun x => p.ord_inc x.property) fun i hi =>
      (Ordinal.cof_le_card _).trans_lt (lt_ord.mp
        (hi.trans_lt (Ordinal.ToType.mk.symm (s z i)).property))

theorem ScaleCut.subsequence (h : ScaleCut J s z g) (p : RowScale J s) (hr : ν.IsRegular)
    (hz : Order.cof (Iio z) = ν) :
    ∃ q : Point ν → Iio z, StrictMono q ∧ IsCofinal (range q) ∧
      ExactUpper J (fun x => ordinalRows s (q x).val) g := by
  let _ := Cardinal.noMaxOrder hr.aleph0_le
  obtain ⟨q,hq,he⟩ := fundamental hz.symm
  refine ⟨q,hq,he,fun x => h.1 (q x),fun b hb => ?_⟩
  obtain ⟨y,hy⟩ := h.2 b hb
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := he y
  obtain ⟨t,ht⟩ := exists_gt x
  exact ⟨t,hy.trans (p.ord_inc (show y.val < (q t).val from hx.trans_lt (hq ht)))⟩

theorem ScaleCut.from_cofinal (p : RowScale J s) {q : Point ν → Point τ}
    (hs : ∀ x, q x < z) (hc : ∀ y < z, ∃ x, y < q x)
    (h : ExactUpper J (fun x => ordinalRows s (q x)) g) : ScaleCut J s z g := by
  refine ⟨fun y => ?_, fun b hb => ?_⟩
  · obtain ⟨x,hx⟩ := hc _ y.property
    exact (p.ord_inc hx).trans (h.1 x)
  obtain ⟨x,hx⟩ := h.2 b hb
  exact ⟨⟨q x,hs x⟩,hx⟩

/-- Choose indices of the given scale, not new sections. At a stage of
cofinality ρ, dominate all its ladder predecessors at coordinates above ρ;
the index also has to lie in the preassigned set D. -/
theorem RowScale.ladder_indices (p : RowScale J s) (hr : ∀ i, (A i).IsRegular)
    (ht : τ.IsRegular) (hl : ν < τ) {D : Set (Point τ)} (hd : IsCofinal D) :
    ∃ q : Point ν → Point τ, StrictMono q ∧ (∀ x, q x ∈ D) ∧
      ∀ ρ y, J.Eventually fun i => ρ < A i →
        ∀ x ∈ ladder ρ y, s (q x) i < s (q y) i := by
  classical
  let _ := Cardinal.noMaxOrder ht.aleph0_le
  let c (y : Point ν) := Order.cof (Iio y)
  have step (y : Point ν) (v : ∀ x, x < y → Point τ) :
      ∃ z ∈ D, (∀ x h, v x h < z) ∧ J.Eventually fun i => c y < A i →
        ∀ x : ladder (c y) y, s (v x.val (ladder_lt x.property)) i < s z i := by
    obtain ⟨u,hu⟩ := strict_bound ht ((initial_small y).trans hl)
      (fun x : Iio y => v x.val x.property)
    have coord (i) : ∃ b : Point (A i), c y < A i →
        ∀ x : ladder (c y) y, s (v x.val (ladder_lt x.property)) i < b := by
      by_cases hi : c y < A i
      · obtain ⟨b,hb⟩ := strict_bound (hr i) ((ladder_small y).trans_lt hi)
          (fun x : ladder (c y) y => s (v x.val (ladder_lt x.property)) i)
        exact ⟨b,fun _ => hb⟩
      exact ⟨s u i,fun h => (hi h).elim⟩
    choose b hb using coord
    obtain ⟨w,hw⟩ := p.cofinal b
    obtain ⟨d,hd'⟩ := exists_gt (max u w)
    obtain ⟨z,hz,hzz⟩ := hd d
    have hz' := hd'.trans_le hzz
    refine ⟨z,hz,fun x h => (hu ⟨x,h⟩).trans ((le_max_left _ _).trans_lt hz'),?_⟩
    exact J.eventually_mono (J.eventually_and hw (p.inc ((le_max_right _ _).trans_lt hz')))
      fun i hi hlo x => (hb i hlo x).trans (hi.1.trans hi.2)
  let q : Point ν → Point τ := wellFounded_lt.fix fun y v => (step y v).choose
  have spec (y) : q y ∈ D ∧ (∀ x < y, q x < q y) ∧ J.Eventually fun i => c y < A i →
      ∀ x : ladder (c y) y, s (q x.val) i < s (q y) i := by
    have eq : q y = (step y (fun x _ => q x)).choose := WellFounded.fix_eq _ _ y
    rw [eq]
    exact (step y (fun x _ => q x)).choose_spec
  refine ⟨q,fun _ y h => (spec y).2.1 _ h,fun x => (spec x).1,fun ρ y => ?_⟩
  by_cases h : c y = ρ
  · subst ρ
    exact J.eventually_mono (spec y).2.2 fun _ hi h' x hx => hi h' ⟨x,hx⟩
  have hem : ladder ρ y = ∅ := if_neg h
  exact J.eventually_of_forall fun _ _ x hx => (notMem_empty _ (hem ▸ hx)).elim

/-- Every preassigned scale has, stationarily often at cofinality ν,
a genuine exact bound whose moving cofinality profile tends to χ.
The profile is not asserted to be the fixed value ν. -/
theorem RowScale.stationary_cuts [Infinite I] (p : RowScale J s)
    (hr : ∀ i, (A i).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #I < χ) (hk : ∀ ρ < χ, J.Eventually fun i => ρ < A i)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {z : Point τ | Order.cof (Iio z) = ν ∧
      ∃ g, ScaleCut J s z g ∧ ∀ ρ < χ, J.Eventually fun i => ρ < (g i).cof} := by
  classical
  intro D hd
  let _ := point_nonempty hv
  let _ := point_nonempty ht
  let _ := WellFoundedLT.toOrderBot (Point τ)
  let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point τ)
  obtain ⟨q,hq,hD,hL⟩ := p.ladder_indices hr ht hl hd.isCofinal
  obtain ⟨b,hb⟩ := strict_bound ht ((mk_ord_toType _).trans_lt hl) q
  have hdq : BddAbove (range q) := ⟨b,forall_mem_range.mpr fun x => (hb x).le⟩
  let z := sSup (range q)
  obtain ⟨hz,hcf⟩ := sup_cofinality hv hq hdq
  have hc (y) (hy : y < z) : ∃ x, y < q x := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := (lt_csSup_iff hdq (range_nonempty q)).mp hy
    exact ⟨x,hx⟩
  have cut : z ∈ StrictLimitPoints D := by
    obtain ⟨x⟩ := point_nonempty hv
    refine ⟨⟨_,hz x⟩,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := hc y hy
    exact ⟨q x,hD x,hx,hz x⟩
  have inc : OrdinalProduct.Increasing J (fun x => ordinalRows s (q x)) :=
    fun _ _ h => p.ord_inc (hq h)
  obtain ⟨g,_,he,hg'⟩ := exact_of_ladders hv hm hi hg inc
    (fun ρ hρ y => J.eventually_mono (J.eventually_and (hk _ hρ) (hL ρ y))
      fun _ hh x hx => (ordinalRows_lt_iff.mpr (hh.2 hh.1 x hx)).le)
  exact ⟨z,⟨hcf,g,ScaleCut.from_cofinal p hz hc he,hg'⟩,
    strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed cut⟩

/-- If a cut cofinality profile is not below the bases, a finite choice
of its actual cofinalities identifies an earlier row, on the same law.
The strict endpoint comes from the *given* value of the scale at z. -/
theorem ScaleCut.slot {n : ℕ}
    {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    (h : ScaleCut K s z g) (p : RowScale K s)
    (hu : K.IsUltrafilterDual) (hk : ∀ j, ℵ₀ ≤ k j)
    (hs : K.Eventually fun j => (k j).IsSingular)
    (hr : ν.IsRegular) (hz : Order.cof (Iio z) = ν)
    (hl : K.Eventually fun j => k j ≤ (g j).cof) :
    ∃ m < n, HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν) := by
  classical
  obtain ⟨q,hq,_,hex⟩ := h.subsequence p hr hz
  obtain ⟨x⟩ := point_nonempty hr
  let _ : Nonempty (Iio z) := ⟨q x⟩
  let P (m : ℕ) (j : I) := (g j).cof = finStep (k j) (m+1)
  have hslot : K.Eventually fun j => ∃ m ∈ Finset.range n, P m j := by
    apply K.eventually_mono (K.eventually_and hl (K.eventually_and hs (h.bound p)))
    intro j hj
    have hreg : (g j).cof.IsRegular :=
      ⟨(hk j).trans hj.1,(Ordinal.cof_ord_cof _).ge⟩
    have hlt := hj.1.lt_of_ne fun h' => hj.2.1.not_isRegular (h'.symm ▸ hreg)
    obtain ⟨m,hm⟩ := mem_finStep_interval hlt
      (Order.lt_succ_iff.mp (show (g j).cof < Order.succ (finStep (k j) n) from
        (hj.2.2.trans_eq (finStep_succ _ _))))
    exact ⟨m.val,Finset.mem_range.mpr m.isLt,hm⟩
  obtain ⟨m,hm,hP⟩ := hu.exists_eventually_of_finset_cover (P := P) (Finset.range n) hslot
  let B j := finStep (k j) (m+1)
  have hB j : (B j).IsRegular := finStep_regular (hk j) m
  let t j := if P m j then g j else (B j).ord
  have ht j : (t j).cof = B j := by
    by_cases hh : P m j
    · simpa only [t,if_pos hh] using (show (g j).cof = B j from hh)
    simpa only [t,if_neg hh] using (hB j).cof_ord
  have he := hex.congr (h := t) (K.eventually_mono hP fun j h' => (if_pos h').symm)
  have hi : OrdinalProduct.Increasing K (fun x => ordinalRows s (q x).val) :=
    fun _ _ h' => p.ord_inc (hq h')
  have hv := he.tcf hu.isProper hr hi (fun j => (hB j).aleph0_le.trans_eq (ht j).symm)
  rw [funext ht] at hv
  exact ⟨m,Finset.mem_range.mp hm,hv⟩

end ScaleCut

section OrderedSlotIndices

variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {s : Point τ → Section A} {g : ℕ → I → Ordinal.{u}} {z : ℕ → Point τ}

noncomputable def sectionOrd (F : Section A) (i : I) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm (F i)).val

end OrderedSlotIndices

section ScaleBoundary

variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- A genuine boundary in a given strict scale. The law may have
incomparabilities; failure of strict domination is the right test. -/
theorem RowScale.first_failure {L : Ideal X} {u : Point ν → Section b}
    (p : RowScale L u) (hl : L.IsProper) {t : Point ν}
    (ht : L.Eventually fun x => g x ≤ ordinalRows u t x) :
    ∃ w, ∀ y, y < w ↔ LtMod L (ordinalRows u y) g := by
  classical
  let A := {y | ¬ LtMod L (ordinalRows u y) g}
  have hA : t ∈ A := fun h => hl.not_eventually_false
    (L.eventually_mono (L.eventually_and ht h) fun _ h' => h'.2.not_ge h'.1)
  obtain ⟨w,hw,hm⟩ := wellFounded_lt.has_min A ⟨t,hA⟩
  refine ⟨w,fun y => ⟨fun hy => Classical.byContradiction fun h => hm _ h hy,?_⟩⟩
  intro h
  rcases lt_trichotomy y w with h'|rfl|h'
  · exact h'
  · exact (hw h).elim
  exact (hw ((p.ord_inc h').trans h)).elim

theorem RowScale.index_lt {L : Ideal X} {u : Point ν → Section b}
    (p : RowScale L u) (hl : L.IsProper) {y t : Point ν}
    (h : LtMod L (ordinalRows u y) (ordinalRows u t)) : y < t := by
  rcases lt_trichotomy y t with h'|rfl|h'
  · exact h'
  · exact (hl.not_eventually_false (L.eventually_mono h fun _ h => lt_irrefl _ h)).elim
  exact (hl.not_eventually_false (L.eventually_mono (h.trans (p.ord_inc h'))
    fun _ h => lt_irrefl _ h)).elim

end ScaleBoundary

end InfinitaryCombinatorics.PCF
