import InfinitaryCombinatorics.PCF.MixedCappedTcf

/-!
# A progressive copy of the low table away from small coordinates
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {X : Type u} {D : Ideal X} {p : X → Point δ} {w : X → ℕ}

/-- Unlike pointwise agreement modulo the inner ideal at each fixed height,
the last clause can be used on joint laws with varying height. -/
theorem LowCutLayer.raised_table (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) :
    ∃ b : Point δ × ℕ → Cardinal.{u}, (∀ z, (b z).IsRegular) ∧
      (∀ z, #(Point δ × ℕ) < b z) ∧ (∀ z, #(Point δ) < b z) ∧
      (∀ z, δ < b z) ∧ ∀ l m, k (e m) < y m l → b (l,m) = y m l := by
  let b (z : Point δ × ℕ) := max (Order.succ δ) (y z.2 z.1)
  have hb (z) : δ < b z := (Order.lt_succ δ).trans_le (le_max_left _ _)
  have hδ : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hδ]
    exact (mul_le_mul' le_rfl hr.uncountable.le).trans_eq (mul_eq_self hr.uncountable.le)
  refine ⟨b,?_,fun z => hp.trans_lt (hb z),fun z => hδ.trans_lt (hb z),hb,?_⟩
  · intro z
    dsimp [b]
    rcases le_total (Order.succ δ) (y z.2 z.1) with h'|h'
    · rw [max_eq_right h']
      exact s.rows.regular _ _
    rw [max_eq_left h']
    exact isRegular_succ hr.uncountable.le
  intro l m hm
  exact max_eq_right (Order.succ_le_of_lt ((hr.large _).trans hm))

end InfinitaryCombinatorics.PCF
