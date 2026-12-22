import Formalizations.UniversalNull.RandomProbability
import Formalizations.UniversalNull.StateDisintegration

/-! Read a dyadic cost at the specified decision level. Refining
both the tested set and the whole cube creates the same number of
free choices, which can be cancelled in the internal naturals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Forest Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w)

include hw in
theoremₛ level_scale (py : pow P w) (hm : M.mem m w) (nm : M.MemberSubset n m)
    (gap : ∀ i, M.mem i G ↔ M.mem i m ∧ ¬ M.mem i n)
    (dec : Decided_d M P X n) (a : Words_d M n X A) (b : Words_d M m X B)
    (slots : pow S G) (fs : fin S) (fa : fin A) (fb : fin B) :
    size Z hw fb = size Z hw fs * size Z hw fa := by
  obtainₛ T,sa := ⟪S × A⟫ using pairs
  have ft := ZF.finite_product_l pairs zf hw fs fa sa
  obtain ⟨tb,bt⟩ := free_bits Z py ((hw.isOrdinal kp).transitive.memberSubset hm)
    nm gap dec a b slots sa
  rw [← size_mul fs fa sa ft]
  exact le_antisymm ((size_le _ _).mpr bt) ((size_le _ _).mpr tb)

include hw in
theoremₛ level_cost (py : pow P w) (hn : M.mem n w)
    (dec : Decided_d M P X n) (a : Words_d M n X A) (u : pow U n)
    (fa : fin A) (fu : fin U) (d : Mesh Z hw) (cost : Cost_d pairs w d.val X) :
    d * size Z hw fa ≤ size Z hw fu := by
  obtain ⟨k,hk,tail⟩ := cost
  obtain ⟨m,hm,nm,km⟩ := join_nat Z hw hn hk
  obtainₛ G,gap := ⟪i ∈ m | i ∉ n⟫
  obtainₛ S,slots := ⟪𝒫(G)⟫
  obtainₛ V,v := ⟪𝒫(m)⟫
  obtain ⟨B,b⟩ := words Z m X
  have fs := ZF.finite_power_l zf pairs hw
    (ZF.finite_subset_l pairs zf (Mesh.small (Z := Z) (hw := hw) ⟨m,hm⟩)
      (Y := G) (fun i h => ((gap i).mp h).1)) slots
  have fv := small_words Z hw hm v
  have fb := ZF.finite_subset_l pairs zf fv (Y := B) (fun i h => (v i).mpr ((b i).mp h).2)
  have fa' := level_scale Z hw py hm nm gap dec a b slots fs fa fb
  have fu' := level_scale Z hw py hm nm gap
    (show Decided_d M P P n from fun _ _ _ h _ => h)
    (cube py ((hw.isOrdinal kp).transitive.memberSubset hn) u)
    (cube py ((hw.isOrdinal kp).transitive.memberSubset hm) v) slots fs fu fv
  obtain ⟨T,p,le⟩ := tail _ hm km _ _ v b
  have ft := ZF.finite_product_l pairs zf hw d.small fb p
  have bd := (size_le (Z := Z) (hw := hw) ft fv).mpr le
  rw [size_mul d.small fb p ft,size_self,fa',fu',mul_left_comm] at bd
  obtain ⟨e,empty,_⟩ := hw.1.1
  have hs := (size_pos (Z := Z) (hw := hw) fs).mpr ⟨e,(slots e).mpr (fun i h => (empty i h).elim)⟩
  exact le_of_mul_le_mul_left bd hs

include hw in
theoremₛ level_tiny (py : pow P w) (hn : M.mem n w)
    (dec : Decided_d M P X n) (a : Words_d M n X A) (u : pow U n)
    (fa : fin A) (fu : fin U) (d : Mesh Z hw) (tiny : Tiny_d pairs w d.val X) :
    d * size Z hw fa ≤ size Z hw fu := by
  obtain ⟨E,pw,cost⟩ := tiny
  exact level_cost Z hw py hn dec a u fa fu d
    (CantorMass.reduce Z cost (inc Z fun i h => (pw i).mpr (d.cardinal.1.transitive.memberSubset h))
      (fun _ h => h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
