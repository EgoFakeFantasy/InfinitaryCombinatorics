import Formalizations.CHBracket.TailBoxes

/-!
# Sequences of Boolean values in the hull

The bit events are finite joins. A signal is a pair of countable
sequences of bits. Each closed-neighbourhood test is a fixed
operation on signals, and there are fewer than κ test parameters.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

section
include M

omit [OrderBot (Stage κ)] in
theorem x_size : #X < κ := M.power_small (mk_nat.trans_lt M.unc)
  (mk_bool.trans_lt (mk_Prop ▸ M.prop_size))

omit [OrderBot (Stage κ)] in
theorem z_size : #Z < κ := M.prod_small M.x_size M.x_size

theorem bits_size [HasHulls κ] : #(Bits (B κ)) ≤ κ :=
  M.function_size (mk_nat.trans_lt M.unc) M.algebra_size

theorem signal_size [HasHulls κ] : #(Signal (B κ)) ≤ κ :=
  size_pair M.inaccessible M.bits_size M.bits_size

end

class Signals (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  bits : M.Collects (id : Bits (B κ) → Bits (B κ))
  pair : M.Allows₂ (@Prod.mk (Bits (B κ)) (Bits (B κ)))
  near : ∀ a n, M.Allows (fun z : Signal (B κ) => nearZ z a n)

theorem signals [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.Signals (κ := κ) := by
  have nb : ∀ᶠ N in fine M.inaccessible,
      ∀ a n, N.Allows (fun z : Signal (B κ) => nearZ z a n) :=
    fine_all _ M.z_size.le fun a => fine_all _ (mk_nat.trans_lt M.unc).le fun n =>
      fine_map _ M.signal_size _
  filter_upwards [fine_collect M.inaccessible M.algebra_size (id : Bits (B κ) → Bits (B κ)),
    fine_pair M.inaccessible M.bits_size M.bits_size,nb] with N a b c
  exact ⟨a,b,c⟩

variable [M.Basic] {I : Type}

theorem good_sum (f : I → Stage κ → B κ) (h : ∀ i, M.Good (f i)) (s : Finset I) :
    M.Good (s.sup f) := by
  induction s using Finset.induction_on with
  | empty => exact M.fixed ⊥
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact Basic.sup (h a) ih

theorem good_finite [Finite I] (f : I → Stage κ → B κ) (h : ∀ i, M.Good (f i)) :
    M.Good (fun j => ⨆ i, f i j) := by
  let := Fintype.ofFinite I
  have k := M.good_sum f h Finset.univ
  rwa [Finset.sup_univ_eq_iSup,show (⨆ i, f i) = (fun j => ⨆ i, f i j)
    from funext fun _ => iSup_apply] at k

theorem good_digit {v : Stage κ → B κ} (d : Bool) (h : M.Good v) :
    M.Good (fun i => digit (v i) d) := by
  cases d
  · exact Basic.compl h
  exact h

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
