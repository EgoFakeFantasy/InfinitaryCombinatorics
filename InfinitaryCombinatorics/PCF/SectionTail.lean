import InfinitaryCombinatorics.PCF.OrderedLowCuts

/-!
# Reindexing a strict scale above a prescribed term
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

theorem interval_tail (ht : τ.IsRegular) (x : Point τ) :
    ∃ f : Point τ → Point τ, StrictMono f ∧ ∀ y, y < f y ∧ x < f y := by
  obtain ⟨p,hp,h⟩ := split_order_skip ht (fun y => max y x)
  have hi : StrictMono p := fun _ _ hy => (max_lt_iff.mp (h _ _ hy)).1
  exact ⟨fun y => p (p y),hi.comp hi,fun y =>
    ⟨(hp y).trans (hp (p y)),(max_lt_iff.mp (h _ _ (hp y))).2⟩⟩

/-- The witnessing sequence consists of actual sections of A. Its
values strictly dominate F and their exact bound is exactly g. -/
def IntervalScale (J : Ideal I) (F : Section A) (g : I → Ordinal.{u})
    (τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ (J.Eventually fun i => g i < (A i).ord) ∧
    ∃ s : Point τ → Section A, OrdinalProduct.Increasing J (ordinalRows s) ∧
      (∀ x, J.Eventually fun i => F i < s x i) ∧ ExactUpper J (ordinalRows s) g

theorem IntervalScale.cof (h : IntervalScale J F g τ) (hj : J.IsProper)
    (hr : ∀ i, (g i).cof.IsRegular) :
    HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ) := by
  obtain ⟨ht,_,s,hi,_,he⟩ := h
  exact he.tcf hj ht hi (fun i => (hr i).aleph0_le)

end InfinitaryCombinatorics.PCF
