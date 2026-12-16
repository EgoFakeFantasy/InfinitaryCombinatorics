import InfinitaryCombinatorics.PCF.MarginSamples

/-!
# One progressive array of the original factors and the actual inner lengths
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

abbrev MarginIndex (δ : Cardinal.{u}) := (Point δ × ℕ) ⊕ (Point δ × ℕ)

def marginArray (A B : Point δ → ℕ → Cardinal.{u}) : MarginIndex δ → Cardinal.{u} :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

theorem MarginInput.reg (h : MarginInput T A B x) (z : MarginIndex δ) :
    (marginArray A B z).IsRegular ∧ δ < marginArray A B z := by
  cases z with
  | inl p => exact h.factors p.1 p.2
  | inr p => exact h.labels p.1 p.2

theorem MarginInput.progressive (h : MarginInput T A B x)
    (hu : ℵ₀ < δ) (z : MarginIndex δ) : #(MarginIndex δ) < marginArray A B z := by
  have hs : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' (mk_ord_toType δ).le hu.le).trans_eq (mul_eq_self hu.le)
  have hc : #(MarginIndex δ) ≤ δ := by
    simp only [MarginIndex,mk_sum,lift_id]
    exact (add_le_add hs hs).trans_eq (add_eq_self hu.le)
  exact hc.trans_lt (h.reg z).2

def marginTest (B : Point δ → ℕ → Cardinal.{u})
    (G : Cardinal.{u} → Set (MarginIndex δ)) (n : ℕ) (i l : Point δ) : Prop :=
  Sum.inl (l,n) ∈ G (B i n)

end InfinitaryCombinatorics.PCF
