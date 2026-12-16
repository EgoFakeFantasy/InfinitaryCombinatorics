import InfinitaryCombinatorics.PCF.ScaleCut

/-!
# Ladder obedience inside any prescribed cofinal subfamily of a scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- Choose indices of the given scale, not new sections. At a stage of
cofinality ρ, dominate all its ladder predecessors at coordinates above ρ;
the index also has to lie in the preassigned set D. -/
theorem RowScale.ladder_indices (p : RowScale J s) (hr : ∀ i, (A i).IsRegular)
    (ht : τ.IsRegular) (hl : ν < τ) {D : Set (Point τ)} (hd : IsCofinal D) :
    ∃ q : Point ν → Point τ, StrictMono q ∧ (∀ x, q x ∈ D) ∧
      ∀ ρ y, J.Eventually fun i => ρ < A i →
        ∀ x ∈ ladder ρ y, s (q x) i < s (q y) i := by
  classical
  letI := Cardinal.noMaxOrder ht.aleph0_le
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

end InfinitaryCombinatorics.PCF
