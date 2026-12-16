import InfinitaryCombinatorics.PCF.PrefixTranslation

/-!
# Initial segments of a prescribed true scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- Strictness here refers to the inequalities modulo J; the factors
themselves are unchanged. -/
structure RowScale (J : Ideal I) (s : Point τ → Section A) : Prop where
  inc : ∀ ⦃x y⦄, x < y → J.Eventually fun i => s x i < s y i
  cofinal : ∀ b : Section A, ∃ x, J.Eventually fun i => b i < s x i

theorem row_scale_exists (hr : ∀ j, (A j).IsRegular) (hj : J.IsProper)
    (ht : HasTrueCofinality (frame A J) (length τ)) :
    ∃ s : Point τ → Section A, RowScale J s := by
  obtain ⟨s,hc,hd⟩ := (tcf_iff_strict_sequence hr hj (true_length_regular hr hj ht)).mp ht
  exact ⟨s,hc,hd⟩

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
  letI := Cardinal.noMaxOrder hr.aleph0_le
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

end InfinitaryCombinatorics.PCF
