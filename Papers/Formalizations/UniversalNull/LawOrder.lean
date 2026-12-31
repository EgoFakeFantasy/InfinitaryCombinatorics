import Formalizations.UniversalNull.ConditionalDigit

/-! Comparisons and subtraction of probabilities are invariant under the choice of a closed mesh interval. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

include hw
theoremₛ reflexive (hr : val r) : ValueLE_d M r r :=
  from_error hr hr (0 : Mesh Z hw) (fun _ => by rw [add_zero])

theoremₛ transitive (hr : val r) (hs : val s) (ht : val t)
    (a : ValueLE_d M r s) (b : ValueLE_d M s t) : ValueLE_d M r t :=
  value_trans Z hr hs ht a b hw

theoremₛ comparison (hr : val r) (hs : val s) (gt : ¬ ValueLE_d M s r) :
    ValueLE_d M r s := by
  have gap : ∃ n : Mesh Z hw, digit hr n + 1 < digit hs n := by
    by_contra bad
    exact gt ((value_le (Z := Z) (hw := hw) hs hr).mpr fun n =>
      le_of_not_gt fun l => bad ⟨n,l⟩)
  obtain ⟨n,g⟩ := gap
  have pos := lt_of_le_of_lt (Mesh.nonneg _) (lt_of_lt_of_le g (digit_le hs n))
  refine (value_le (Z := Z) (hw := hw) hr hs).mpr fun p => le_of_mul_le_mul_right ?_ pos
  exact le_trans (coherent hr p n)
    (le_trans (mul_le_mul_of_nonneg_right g.le p.nonneg) (coherent hs n p))

theoremₛ lower_zero (hr : val r) (hs : val s) (zero : ¬ NonzeroValue_d M r) :
    ValueLE_d M r s := by
  refine (value_le (Z := Z) (hw := hw) hr hs).mpr fun n => ?_
  exact le_trans (le_of_not_gt (fun h => zero ⟨_,_,digit_entry hr n,(pos_iff _).mp h⟩))
    (Mesh.nonneg _)

theoremₛ cancel_mass (hr : val r) (hs : val s) (ht : val t) (hi : val i) (hj : val j) (hk : val k)
    (sum : RealSum_d pairs w r s t) (sum' : RealSum_d pairs w i j k)
    (le : ValueLE_d M i r) (all : ValueLE_d M t k) : ValueLE_d M s j := by
  let c : Mesh Z hw := 1+1
  apply from_error hs hj (c+1+c+1)
  intro n
  have a := sum_error hr hs ht sum n
  have b := sum_error hi hj hk sum' n
  have h := (value_le hi hr).mp le n
  have g := (value_le ht hk).mp all n
  apply le_of_add_le_add_left (a := digit hr n)
  calc
    _ ≤ digit ht n + c := a.1
    _ ≤ digit hk n + 1 + c := add_le_add_left g _
    _ ≤ digit hi n + digit hj n + c + 1 + c := add_le_add_left (add_le_add_left b.2 _) _
    _ ≤ digit hr n + 1 + digit hj n + c + 1 + c :=
      add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left h _) _) _) _
    _ = _ := by ac_rfl

theoremₛ add_null (hr : val r) (hs : val s) (ht : val t) (sum : RealSum_d pairs w r s t)
    (zero : ¬ NonzeroValue_d M s) : ValueLE_d M t r := by
  apply from_error ht hr (1+1 : Mesh Z hw)
  intro n
  have e := (sum_error hr hs ht sum n).2
  have z : digit hs n = 0 := le_antisymm
    (le_of_not_gt (fun h => zero ⟨_,_,digit_entry hs n,(pos_iff _).mp h⟩)) (Mesh.nonneg _)
  rwa [z,add_zero] at e

theoremₛ zero_difference (hr : val r) (hs : val s) (ht : val t) (sum : RealSum_d pairs w r s t)
    (le : ValueLE_d M t r) : ¬ NonzeroValue_d M s := by
  intro pos
  obtain ⟨n,_,large⟩ := big_digit (Z := Z) (hw := hw) hs pos ((1+(1+1))+1)
  apply (Mesh.step.mpr large).not_ge
  apply le_of_add_le_add_left (a := digit hr n)
  rw [← add_assoc]
  exact le_trans (sum_error hr hs ht sum n).1
    (add_le_add_left ((value_le ht hr).mp le n) _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
