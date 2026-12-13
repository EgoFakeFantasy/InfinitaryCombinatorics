import InfinitaryCombinatorics.Forcing.CohenNames

/-! Counting nice names. A Boolean value can be coded by a countable
sequence with a blank symbol, including the empty antichain. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

theorem CCC.size {P : Type} [Preorder P] (cc : CCC P) :
    #(Completion P) ≤ (#P + 1) ^ ℵ₀ := by
  classical
  choose A count _ _ join using cc.read
  let codes (b : Completion P) := insert (none : Option P) (some '' A b)
  have ex (b : Completion P) : ∃ f : ℕ → Option P, codes b = range f :=
    ((count b).image some |>.insert none).exists_eq_range (insert_nonempty _ _)
  choose f hf using ex
  have inj : Function.Injective f := by
    intro b c e
    have eq : codes b = codes c := (hf b).trans ((congrArg range e).trans (hf c).symm)
    have ac : A b = A c := by
      ext p
      have := Set.ext_iff.mp eq (some p)
      simpa [codes] using this
    exact (join b).trans ((congrArg (fun S : Set P => ⨆ p ∈ S, cone p) ac).trans (join c).symm)
  simpa only [mk_arrow,lift_id,mk_nat,mk_option] using mk_le_of_injective inj

theorem count_sequences {X : Type} {κ : Cardinal} (le : #X ≤ κ)
    (pow : κ ^ ℵ₀ = κ) : #(ℕ → X) ≤ κ := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right le).trans_eq pow

namespace Cohen

abbrev Algebra (I : Type) := Completion (Poset (I × ℕ))

theorem size {I : Type} (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    #(Algebra I) ≤ #I := by
  haveI : Infinite I := aleph0_le_mk_iff.mp big
  have bound : #(Poset (I × ℕ)) ≤ #I := by
    have h : #(Poset (I × ℕ)) ≤ #(Finset ((I × ℕ) × ℕ)) :=
      mk_le_of_injective (f := graph) (fun _ _ e => Subtype.ext e)
    rw [mk_finset_of_infinite,mk_prod,lift_id,lift_id,mk_prod,lift_id,lift_id,mk_nat,
      mul_eq_max big le_rfl,max_eq_left big,mul_eq_max big le_rfl,max_eq_left big] at h
    exact h
  refine ((knaster (I × ℕ)).ccc.size).trans ((power_le_power_right ?_).trans_eq pow)
  exact (add_le_add bound (one_le_aleph0.trans big)).trans_eq (add_eq_self big)

end Cohen


end InfinitaryCombinatorics.Forcing
