import InfinitaryCombinatorics.PCF.DescendingTables
import InfinitaryCombinatorics.PCF.MeetingLayers
import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial

/-!
# Countable meeting families from local nonstationarity

For each input of size ℵ₁, a single finite stage contains uncountably
many small cells. The corresponding finite history can be thinned to an
infinite countable row. One preselected table contains all its points.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {κ ρ : Cardinal.{u}}

/-- The bound κ controls only the number of tables. The ambient set can
be arbitrary of size at most κ, and the test set can have any uncountable size. -/
theorem QuietThrough.meeting_tables (h : QuietThrough κ) (hk : ℵ₁ ≤ κ)
    {X : Type u} (size : #X ≤ κ) :
    ∃ F : Set (Set X), #F ≤ κ ∧ (∀ t ∈ F, #t = ℵ₀) ∧
      ∀ A : Set X, ℵ₁ ≤ #A → ∃ t ∈ F, #(t ∩ A : Set X) = ℵ₀ := by
  rcases hk.eq_or_lt with eq | big
  · have small : #(Set.univ : Set X) ≤ ℵ₁ := (mk_univ).trans_le (size.trans_eq eq.symm)
    obtain ⟨B,sub,num,cover⟩ := small_countable_rows small
    refine ⟨{t ∈ B | #t = ℵ₀},(mk_le_mk_of_subset (sep_subset _ _)).trans (num.trans hk),
      fun _ ht => ht.2,?_⟩
    intro A large
    have inf : A.Infinite := fun fin =>
      (aleph0_lt_aleph_one.trans_le large).not_ge fin.countable.le_aleph0
    obtain ⟨d,inA,count,infd⟩ := inf.exists_subset_countable_infinite
    obtain ⟨t,mem,inc⟩ := cover d ⟨count,subset_univ _⟩
    have upper := (sub mem).1.le_aleph0
    have lower := aleph0_le_mk_iff.mpr infd.to_subtype
    exact ⟨t,⟨mem,le_antisymm upper (lower.trans (mk_le_mk_of_subset inc))⟩,
      le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans upper)
        (lower.trans (mk_le_mk_of_subset (subset_inter inc inA)))⟩
  let Y := Point (ℵ₁ : Cardinal.{u})
  have len : #Y = ℵ₁ := mk_ord_toType _
  have many : ¬ (Set.univ : Set Y).Countable := by
    intro cnt
    exact aleph0_lt_aleph_one.not_ge
      (len.symm.trans_le ((mk_univ).ge.trans cnt.le_aleph0))
  obtain ⟨L,layer,descend⟩ := h.meeting_layers (Y := Y) big size
  obtain ⟨F,num,card,capture⟩ := tables_of_layers hk L (fun n => (layer n).1)
    (fun n => (layer n).2)
  refine ⟨F,num,card,?_⟩
  intro A large
  obtain ⟨b⟩ : Nonempty (Y ↪ A) := len.trans_le large
  let x (i : Y) := (b i).val
  have inj : Function.Injective x := Subtype.val_injective.comp b.injective
  obtain ⟨e,r,reg,high,low,mem,shrink,rows⟩ := descend x len.le
  obtain ⟨n,wide⟩ := uncountable_small_stage many e shrink
  obtain ⟨v,sub,inf,good⟩ := h.thin_history reg high low n wide
  obtain ⟨Q,hQ,all⟩ := rows n v good
  have cardv : #(x '' v) = ℵ₀ := le_antisymm (good.1.image x).le_aleph0
    (aleph0_le_mk_iff.mpr (inf.image inj.injOn).to_subtype)
  have located : ∀ z ∈ x '' v, ∃ Z ∈ Q, #Z ≤ ℵ₁ ∧ z ∈ Z := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨e n i,all (mem_image_of_mem _ hi),sub hi,mem n i⟩
  obtain ⟨t,ht,inc⟩ := capture n Q hQ _ cardv located
  have inA : x '' v ⊆ A := image_subset_iff.mpr fun i _ => (b i).property
  exact ⟨t,ht,le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq (card t ht))
    (cardv.ge.trans (mk_le_mk_of_subset (subset_inter inc inA)))⟩

theorem QuietThrough.mono (h : QuietThrough κ) (le : ρ ≤ κ) : QuietThrough ρ :=
  fun L low => h L (low.trans le)

/-- All meeting families through the same bound, including singular ρ. -/
theorem QuietThrough.meeting (h : QuietThrough κ) (hr : ℵ₁ ≤ ρ) (le : ρ ≤ κ) :
    ShelahGuessing.H ℵ₁ ρ := by
  obtain ⟨F,num,card,hit⟩ := (h.mono le).meeting_tables hr (mk_ord_toType ρ).le
  exact ⟨F,num,card,fun A ha => hit A ha.ge⟩

theorem stationary_high_of_not_meeting (hr : ℵ₁ ≤ ρ)
    (fail : ¬ ShelahGuessing.H ℵ₁ ρ) :
    ∃ L ≤ ρ, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) := by
  by_contra! h
  exact fail (QuietThrough.meeting h hr le_rfl)

end InfinitaryCombinatorics.PCF
