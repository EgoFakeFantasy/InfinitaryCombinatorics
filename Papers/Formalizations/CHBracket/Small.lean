import Formalizations.CHBracket.Description

/-!
Coding the forcing before applying the chain condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

abbrev P (κ : Cardinal.{0}) [OrderBot (Stage κ)] := Iter (Stage κ)
abbrev B (κ : Cardinal.{0}) [OrderBot (Stage κ)] := Completion (P κ)

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

include M

omit [OrderBot (Stage κ)] in
theorem sigma_size {X : Stage κ → Type} (small : ∀ i, #(X i) < κ) :
    #(Σ i, X i) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  rw [mk_ord_toType]
  exact (mul_le_mul_right (ciSup_le' fun i => (small i).le) _).trans_eq (mul_eq_self M.unc.le)

omit [OrderBot (Stage κ)] in
theorem function_size {Y T : Type} (s : #Y < κ) (t : #T ≤ κ) : #(Y → T) ≤ κ := by
  obtain ⟨e⟩ := t.trans_eq (mk_ord_toType κ).symm
  let f (g : Y → T) (y : Y) := e (g y)
  have bounded (g : Y → T) : ∃ i : Stage κ, ∀ y, f g y < i :=
    boundStage M.regular s (f g)
  let enc (g : Y → T) : Σ i : Stage κ, (Y → Iio i) :=
    ⟨(bounded g).choose,fun y => ⟨f g y,(bounded g).choose_spec y⟩⟩
  have inj : Function.Injective enc := by
    intro g h eq
    apply funext
    intro y
    exact e.injective (congrArg (fun u : Σ i : Stage κ, (Y → Iio i) => (u.2 y).val) eq)
  exact (mk_le_of_injective inj).trans (M.sigma_size fun i => M.power_small s (initial i))

theorem iteration_size : #(P κ) ≤ κ := by
  let code (p : P κ) := (listOf p,describe p (listOf p))
  have inj : Function.Injective code := by
    intro p q eq
    obtain ⟨l,d⟩ := Prod.mk.inj eq
    have n : Moves p q (range (listOf p)) id :=
      same_description (recorded p) (recorded q) d (congrFun l)
    exact (same_description (e := id) (recorded p) (recorded p) rfl (fun _ => rfl)).unique n
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' (M.function_size (mk_nat.trans_lt M.unc) (mk_ord_toType κ).le)
    M.description_small.le).trans_eq (mul_eq_self M.unc.le)

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
