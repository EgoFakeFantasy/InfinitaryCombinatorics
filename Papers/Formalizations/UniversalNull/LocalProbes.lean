import Formalizations.UniversalNull.CutGenerators
import Formalizations.UniversalNull.PanelMarks

/-! A local comparison principle for finitely additive probes. Each decision of the dominating charge is tested to one unit at its own internal mesh. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}

section
variable (M : Structure.{u})
set_predicate CloseAt_d / closeAt_m (n r s) in M :=
  ⟪∀ k l, entry_sat_l(n,k,r) → entry_sat_l(n,l,s) →
    (∀ i ∈ k, i ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)) ∧
    (∀ i ∈ l, i ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(i,k))⟫

set_predicate PaysMarks_d / paysMarks_m (w T a σ) in M :=
  ⟪∀ x r, entry_sat_l(x,r,σ) → ∀ n ∈ w, ∀ k ∈ w, ∀ Y,
    Pricing.mark_sat_l(T,x,n,k,Y) → a ∈ Y →
    ∀ l, entry_sat_l(n,l,r) →
    (∀ i ∈ k, i ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)) ∧
    (∀ i ∈ l, i ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(i,k))⟫
end

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate BoundedSum_d / boundedSum_m (w B S z σ f) in M using Λ :=
  ⟪(∀ x ∈ B, ∃ r, entry_sat_l(x,r,f)) ∧
    (∀ x r, entry_sat_l(x,r,f) → unitReal_sat_l(w,r)) ∧
    (∀ x y d r s t, entry_sat_l(x,r,f) → entry_sat_l(y,s,f) → entry_sat_l(d,t,f) →
      BooleanZF.meet_sat_d(B,S,x,y,z) → BooleanZF.join_sat_d(B,S,x,y,d) → realSum_sat_l(w,r,s,t)) ∧
    ∀ x ∈ B, ∀ r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,σ) → valueLE_sat_l(r,s)⟫

set_predicate ProbePair_d / probePair_m (w B S z T Q a σ f g) in M using Λ :=
  ⟪charge_sat_l(w,B,S,z,σ) ∧ paysMarks_sat_l(w,T,a,σ) ∧
    boundedSum_sat_l(w,B,S,z,σ,f) ∧ boundedSum_sat_l(w,B,S,z,σ,g) ∧
    ∀ y ∈ Q, equalPrice_sat_l(f,g,y)⟫

set_predicate LocalEquality_d / localEquality_m (w B S z T Q D R x) in M using Λ :=
  ⟪∀ n ∈ w, ∀ p ∈ D, ∃ q ∈ D, entry_sat_l(q,p,R) ∧
    ∀ a ∈ D, entry_sat_l(a,q,R) → ∀ σ f g, probePair_sat_l(w,B,S,z,T,Q,a,σ,f,g) →
      ∀ r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,g) → closeAt_sat_l(n,r,s)⟫
end

include Z in
theoremₛ bounded_additive (pay : BoundedSum_d pairs w B S z σ f) :
    AdditivePrices Z Z id w B S z f := ⟨pay.1,pay.2.1,pay.2.2.1⟩

include Z in
theoremₛ digit_gap_iff (a b : Mesh Z hw) :
    (∀ i, M.mem i a.val → M.mem i b.val ∨ i = b.val) ↔ a ≤ b+1 := by
  constructor
  · intro h
    apply inc Z
    intro i hi
    exact (Mesh.succ b i).mpr ((h i hi).imp_right fun e => by rw [e]; exact fun _ => Iff.rfl)
  intro h i hi
  have mem : M.mem i (b+1).val := by
    rcases (le_iff_mem_eq _ _).mp h with l|e
    · exact (b+1).cardinal.1.transitive _ l i hi
    exact e ▸ hi
  exact ((Mesh.succ b i).mp mem).imp_right (Z.1.eq_of_same_members _ _)

include Z hw in
theoremₛ digit_close_iff (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (m : Mesh Z hw) :
    CloseAt_d M m.val r s ↔ Near (digit hr m) (digit hs m) 1 := by
  constructor
  · intro c
    have e := c _ _ (digit_entry hr m) (digit_entry hs m)
    exact ⟨(digit_gap_iff Z hw _ _).mp e.1,(digit_gap_iff Z hw _ _).mp e.2⟩
  intro c k l nk nl
  rw [← digit_at hr nk,← digit_at hs nl]
  exact ⟨(digit_gap_iff Z hw _ _).mpr c.1,(digit_gap_iff Z hw _ _).mpr c.2⟩

include Z hw in
theoremₛ refine_digit (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s) (m c : Mesh Z hw)
    (h : digit hr ((c+1)*m+1) ≤ digit hs ((c+1)*m+1) + c) :
    digit hr m ≤ digit hs m + 1 := by
  let n := (c+1)*m+1
  have bd : digit hr m*n ≤ (digit hs m+1)*n + (c+1)*m := by
    calc
      _ ≤ (digit hr n+1)*m := coherent hr m n
      _ ≤ (digit hs n+c+1)*m := mul_le_mul_of_nonneg_right (add_le_add_left h _) m.nonneg
      _ = digit hs n*m + (c+1)*m := by rw [add_assoc,add_mul]
      _ ≤ _ := add_le_add_left (coherent hs n m) _
  apply le_of_not_gt
  intro lt
  have le := le_trans (mul_le_mul_of_nonneg_right (step.mp lt) n.nonneg) bd
  rw [add_mul,one_mul] at le
  exact (grows ((c+1)*m) Mesh.one_pos).not_ge (le_of_add_le_add_left le)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
