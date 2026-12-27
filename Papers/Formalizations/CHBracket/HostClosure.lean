import Formalizations.CHBracket.SkolemPart

/-!
# Closing under the Skolem functions, traces and sequences

At most κ points are added in each round. Every countable tuple
in the final union occurs together below a single round.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Reflection
namespace LocalClosure
variable {T : Type 1} (step : Set T → Set T)

def stage (i : Stage κ) : Set T :=
  step (⋃ j : Iio i, stage j.val)
termination_by i
decreasing_by exact j.property

def prev (i : Stage κ) := ⋃ j : Iio i, stage step j.val

def result (κ : Cardinal.{0}) := ⋃ i : Stage κ, stage step i

theorem included (i : Stage κ) : step (prev step i) ⊆ result step κ := by
  rw [show step (prev step i) = stage step i from (stage.eq_1 step i).symm]
  exact subset_iUnion (fun j => stage step j) i

variable (m : MeasureAt κ)
include m

theorem size (h : ∀ s : Set T, Fits κ s → Fits κ (step s)) : Fits κ (result step κ) := by
  refine Fits.lift_bunch m.unc.le (mk_ord_toType κ).le _ ?_
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [stage]
    exact h _ (Fits.lift_bunch m.unc.le (MeasureAt.initial i).le _
      fun j => ih _ j.property)

theorem reach {Y : Type} (s : #Y < κ) (f : Y → T) (h : ∀ y, f y ∈ result step κ) :
    ∃ p, (∀ y, f y ∈ p) ∧ step p ⊆ result step κ := by
  obtain ⟨i,t⟩ := captured m (fun j => stage step j) s f h
  exact ⟨_,t,included step i⟩

def extend (o : Ops T) (L : Set T) (g : T → T) (d : (ℕ → T) → T) (s : Set T) : Set T :=
  L ∪ o.added s ∪ Set.range (fun x : s => g x.val) ∪ Set.range (fun f : ℕ → s => d (fun i => (f i).val))

theorem obtain_closed (o : Ops T) (L : Set T) (g : T → T) (d : (ℕ → T) → T) (a : Fits κ L) :
    ∃ s : Set T, Fits κ s ∧ L ⊆ s ∧ o.Closed s ∧ (∀ x ∈ s, g x ∈ s) ∧
      ∀ f, (∀ n, f n ∈ s) → d f ∈ s := by
  let e := extend o L g d
  have u : ∀ t : Set T, Fits κ t → Fits κ (e t) := fun t h =>
    Fits.plus m.unc.le (Fits.plus m.unc.le (Fits.plus m.unc.le a (o.size _ m h)) (h.range _))
      ((h.maps m (mk_nat.trans_lt m.unc)).range _)
  refine ⟨result e κ,size e m u,?_,o.closed _ m ?_,?_,?_⟩
  · intro x hx
    obtain ⟨i⟩ : Nonempty (Stage κ) :=
      mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne (aleph0_pos.trans m.unc).ne')
    exact included e i (.inl (.inl (.inl hx)))
  · intro Y t f h
    obtain ⟨p,b,g⟩ := reach e m t f h
    exact ⟨p,b,fun _ z => g (.inl (.inl (.inr z)))⟩
  · intro x hx
    obtain ⟨p,b,r⟩ := reach e m (mk_nat.trans_lt m.unc) (fun _ => x) (fun _ => hx)
    exact r (.inl (.inr ⟨⟨x,b 0⟩,rfl⟩))
  intro f h
  obtain ⟨p,b,g⟩ := reach e m (mk_nat.trans_lt m.unc) f h
  exact g (.inr ⟨fun i => ⟨_,b i⟩,rfl⟩)

end LocalClosure
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
