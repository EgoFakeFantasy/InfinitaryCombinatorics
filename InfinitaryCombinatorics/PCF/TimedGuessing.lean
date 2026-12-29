import InfinitaryCombinatorics.PCF.TimedChains
import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalDefs

/-!
# Early hits from approximations to a short cofinal map

A row of E may be partial, with an empty value at undefined positions.
For each countable set of positions the approximating row must be early.
Neither a single row for all positions nor a prior enumeration of
countable subsets of the initial segment is required.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
open scoped Ordinal
universe u
variable {ν : Cardinal.{u}}

/-- A short cofinal map each of whose countable restrictions is
covered pointwise by some row indexed below γ. -/
def EarlyApproximation (E : Point ν → Point ν → Set (Point ν)) (γ : Point ν) : Prop :=
  ∃ ζ < γ, ∃ e : Iio ζ → Iio γ, IsCofinal (range e) ∧
    ∀ t : Set (Iio ζ), t.Countable → ∃ ξ < γ, ∀ p ∈ t, (e p).val ∈ E ξ p.val

namespace Timed

private theorem closed_segment_lt (reg : ν.IsRegular) (α : Point ν) : #(Iic α) < ν := by
  have h : ℵ₀ ≤ #(Point ν) := reg.aleph0_le.trans_eq (mk_ord_toType _).symm
  exact (mk_Iic_lt α (by simp [Point]) h).trans_eq (mk_ord_toType _)

/-- For a fixed length ζ, fewer than ν candidates per row suffice.
The successful row is always one of the early ones used to approximate e. -/
theorem tables_for_length (h : QuietThrough ν) (reg : ν.IsRegular)
    (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
    (E : Point ν → Point ν → Set (Point ν)) (width : ∀ ξ p, #(E ξ p) ≤ ℵ₁)
    (ζ : Point ν) :
    ∃ F : Point ν → Set (Set (Point ν)), (∀ ξ, #(F ξ) < ν) ∧
      (∀ ξ, ∀ d ∈ F ξ, #d = ℵ₀) ∧
      ∀ (γ : Point ν) (e : Iio ζ → Iio γ), IsCofinal (range e) →
      (∀ t : Set (Iio ζ), t.Countable → ∃ ξ < γ, ∀ p ∈ t, (e p).val ∈ E ξ p.val) →
      ∀ w ⊆ Iio γ, ℵ₁ ≤ #w → ∃ ξ < γ, ∃ d ∈ F ξ, #(d ∩ w : Set (Point ν)) = ℵ₀ := by
  classical
  let σ := max ℵ₁ #(Iio ζ)
  have hs : ℵ₁ ≤ σ := le_max_left _ _
  have lt : σ < ν := max_lt high (ShelahGuessing.size_below ζ)
  obtain ⟨T,num,count,pick⟩ := label_tables hs (h.meeting hs lt.le)
  obtain ⟨g⟩ : Nonempty (Iio ζ ↪ Point σ) :=
    (le_max_right ℵ₁ #(Iio ζ)).trans_eq (mk_ord_toType σ).symm
  let pos (t : T) := g ⁻¹' t.val
  have small (t : T) : #(pos t) ≤ ℵ₀ :=
    (mk_preimage_of_injective g t.val g.injective).trans (count _ t.property)
  let root (k : Point ν × T) := ⋃ p : pos k.2, Iic '' E k.1 p.val.val
  have size (k) : #(root k) ≤ ℵ₁ :=
    union_size aleph0_lt_aleph_one.le ((small k.2).trans aleph0_lt_aleph_one.le)
      (fun p => mk_image_le.trans (width _ _))
  obtain ⟨F,short,card,hit⟩ :=
    tables_for_roots h reg hs (lim.succ_lt lt) num count pick root size
  let family (ξ : Point ν) := ⋃ t : T, F (ξ,t)
  have few (ξ) : #(family ξ) < ν :=
    (card_iUnion_lt_iff_forall_of_isRegular reg (num.trans_lt lt)).mpr (fun t => short (ξ,t))
  have lengths (ξ) : ∀ d ∈ family ξ, #d = ℵ₀ := by
    intro d hd
    obtain ⟨t,ht⟩ := mem_iUnion.mp hd
    exact card (ξ,t) d ht
  refine ⟨family,few,lengths,?_⟩
  intro γ e cof approx w below many
  choose ξ early covers using fun t : T =>
    approx (pos t) (le_aleph0_iff_set_countable.mp (small t))
  let Y := Point (ℵ₁ : Cardinal.{u})
  have len : #Y = ℵ₁ := mk_ord_toType _
  obtain ⟨b⟩ : Nonempty (Y ↪ w) := len.trans_le many
  let x (i : Y) := (b i).val
  have inj : Function.Injective x := Subtype.val_injective.comp b.injective
  have locate (i : Y) : ∃ p : Iio ζ, x i ≤ (e p).val := by
    obtain ⟨_,⟨p,rfl⟩,le⟩ := cof ⟨x i,below (b i).property⟩
    exact ⟨p,le⟩
  choose p hp using locate
  let cell (i : Y) := Iic (e (p i)).val
  let labels (i : Y) : Finset (Point σ) := {g (p i)}
  let index (t : T) := (ξ t,t)
  have start (t : T) (i : Y) (good : (labels i : Set (Point σ)) ⊆ t.val) :
      cell i ∈ root (index t) := by
    have pin : p i ∈ pos t := good (show g (p i) ∈ (labels i : Set (Point σ)) by simp [labels])
    exact mem_iUnion.mpr ⟨⟨p i,pin⟩,mem_image_of_mem Iic (covers t _ pin)⟩
  obtain ⟨t,d,hd,hdx⟩ := hit Y x len inj cell hp (fun i => closed_segment_lt reg _)
    labels index start
  have inc : range x ⊆ w := range_subset_iff.mpr fun i => (b i).property
  exact ⟨ξ t,early t,d,mem_iUnion.mpr ⟨t,hd⟩,
    le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq (card _ _ hd))
      (hdx.ge.trans (mk_le_mk_of_subset (inter_subset_inter_right _ inc)))⟩

end Timed

/-- The tables and club are fixed before any requested point or map.
Every uncountable subset of a requested initial segment is hit infinitely
often by one table whose index is strictly below the point. -/
theorem timed_guessing_of_approximation (reg : ν.IsRegular)
    (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
    (quiet : ∀ L < ν, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))
    (E : Point ν → Point ν → Set (Point ν)) (width : ∀ ξ p, #(E ξ p) ≤ ℵ₁) :
    ∃ (D : Point ν → Set (Point ν)) (C : Set (Point ν)),
      (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
      ∀ γ ∈ C, EarlyApproximation E γ →
        ∀ w ⊆ Iio γ, ℵ₁ ≤ #w → ∃ i < γ, #(D i ∩ w : Set (Point ν)) = ℵ₀ := by
  have h : QuietThrough ν := by
    intro L le hs
    exact quiet L (le.lt_of_ne (fun eq => reg.not_isSingular (eq ▸ hs))) hs
  choose F short card hit using Timed.tables_for_length h reg lim high E width
  let P (α : Point ν) := ⋃ ζ : Iic α, ⋃ ξ : Iic α, F ζ.val ξ.val
  have num (α) : #(P α) < ν := by
    have few := Timed.closed_segment_lt reg α
    exact (card_iUnion_lt_iff_forall_of_isRegular reg few).mpr fun ζ =>
      (card_iUnion_lt_iff_forall_of_isRegular reg few).mpr fun ξ => short ζ.val ξ.val
  obtain ⟨D,C,hD,hC,early⟩ :=
    ShelahGuessing.enumerate_lists reg (aleph0_lt_aleph_one.trans high) P num
  refine ⟨D,C,hD,hC,?_⟩
  rintro γ hγ ⟨ζ,hζ,e,cof,approx⟩ w sub size
  obtain ⟨ξ,hξ,d,hd,good⟩ := hit ζ γ e cof approx w sub size
  have inc : d ∈ P (max ζ ξ) :=
    mem_iUnion.mpr ⟨⟨ζ,mem_Iic.mpr (le_max_left _ _)⟩,
      mem_iUnion.mpr ⟨⟨ξ,mem_Iic.mpr (le_max_right _ _)⟩,hd⟩⟩
  obtain ⟨i,hi,eq⟩ := early γ hγ _ (max_lt hζ hξ) d inc (card ζ ξ d hd)
  exact ⟨i,hi,by rw [eq]; exact good⟩

/-- The cofinal order-type formulation at requested points, with the
same test sets as the successor principle. -/
theorem timed_g_of_approximation (reg : ν.IsRegular)
    (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
    (quiet : ∀ L < ν, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))
    (E : Point ν → Point ν → Set (Point ν)) (width : ∀ ξ p, #(E ξ p) ≤ ℵ₁) :
    ∃ (D : Point ν → Set (Point ν)) (C : Set (Point ν)),
      (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
      ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation E γ →
        ∀ w, ShelahGuessing.CofinalIn w γ → typeLT w = (ℵ₁ : Cardinal.{u}).ord →
          ∃ i < γ, #(D i ∩ w : Set (Point ν)) = ℵ₀ := by
  obtain ⟨D,C,hD,hC,hit⟩ := timed_guessing_of_approximation reg lim high quiet E width
  exact ⟨D,C,hD,hC,fun γ hγ _ approx w cof ord =>
    hit γ hγ approx w cof.1 (ShelahGuessing.size_of_type ord).ge⟩

end InfinitaryCombinatorics.PCF
