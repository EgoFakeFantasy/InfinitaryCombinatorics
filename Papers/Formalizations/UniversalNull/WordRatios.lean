import Formalizations.UniversalNull.ExhaustiveProbability

/-! The ratio of word counts is unchanged on every refinement. -/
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
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (py : pow P w)

include hw in
theoremₛ cube_positive (pw : pow W n) (fw : fin W) : 0 < size Z hw fw := by
  obtain ⟨e,empty,_⟩ := hw.1.1
  exact (size_pos fw).mpr ⟨e,(pw _).mpr fun i h => (empty i h).elim⟩

include hw py in
theoremₛ level_ratio (hn : M.mem n w) (hm : M.mem m w) (nm : M.MemberSubset n m)
    (dec : Decided_d M P X n) (a : Words_d M n X A) (b : Words_d M m X B)
    (u : pow U n) (v : pow W m) (fa : fin A) (fb : fin B) (fu : fin U) (fw : fin W) :
    size Z hw fb * size Z hw fu = size Z hw fa * size Z hw fw := by
  obtainₛ G,gap := ⟪i ∈ m | i ∉ n⟫
  obtainₛ S,slots := ⟪𝒫(G)⟫
  have fs := ZF.finite_power_l zf pairs hw
    (ZF.finite_subset_l pairs zf (Mesh.small (Z := Z) (hw := hw) ⟨m,hm⟩)
      (Y := G) (fun i h => ((gap i).mp h).1)) slots
  have fa' := level_scale Z hw py hm nm gap dec a b slots fs fa fb
  have fu' := level_scale Z hw py hm nm gap
    (show Decided_d M P P n from fun _ _ _ h _ => h)
    (cube py ((hw.isOrdinal kp).transitive.memberSubset hn) u)
    (cube py ((hw.isOrdinal kp).transitive.memberSubset hm) v) slots fs fu fw
  rw [fa',fu']
  ac_rfl

theorem level_le {hw : M.IsOmega w} {a b u v : Mesh Z hw} (hu : 0 < u)
    (hv : 0 < v) (eq : b*u = a*v) (i j k : Mesh Z hw) :
    i*u ≤ j*a+k*u ↔ i*v ≤ j*b+k*v := by
  have other : (i*u)*v ≤ (j*a+k*u)*v ↔ (i*v)*u ≤ (j*b+k*v)*u := by
    rw [add_mul,add_mul,mul_assoc j,mul_assoc j,eq,mul_right_comm i,mul_right_comm k]
  exact ⟨fun h => le_of_mul_le_mul_right (other.mp (mul_le_mul_of_nonneg_right h hv.le)) hu,
    fun h => le_of_mul_le_mul_right (other.mpr (mul_le_mul_of_nonneg_right h hu.le)) hv⟩

theorem no_loss {hw : M.IsOmega w} {i p q h u a : Mesh Z hw} (ip : i ≤ p)
    (count : i*q ≤ p*h) (le : h ≤ a) (bound : u+h ≤ q+a) : i*u ≤ p*a := by
  obtain ⟨b,hb⟩ : ∃ b, h+b = a := by
    rcases le.eq_or_lt with eq|lt
    · exact ⟨0,by rw [add_zero,eq]⟩
    obtain ⟨b,_,eq⟩ := gap lt
    exact ⟨b,eq⟩
  rw [← hb,add_comm h,← add_assoc] at bound
  calc
    _ ≤ i*(q+b) := mul_le_mul_of_nonneg_left (le_of_add_le_add_right bound) i.nonneg
    _ = i*q+i*b := mul_add _ _ _
    _ ≤ p*h+p*b := add_le_add count (mul_le_mul_of_nonneg_right ip b.nonneg)
    _ = _ := by rw [← mul_add,hb]

include hw in
theoremₛ words_finite (hn : M.mem n w) (a : Words_d M n X A) : fin A := by
  obtainₛ U,pw := ⟪𝒫(n)⟫
  exact ZF.finite_subset_l pairs zf (small_words Z hw hn pw)
    (fun x h => (pw x).mpr ((a x).mp h).2)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
