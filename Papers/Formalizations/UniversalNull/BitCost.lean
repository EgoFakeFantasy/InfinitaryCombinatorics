import Formalizations.UniversalNull.PrefixScale

/-! Evaluate a dyadic cost on any internally finite deciding set of bits. The same free-bit factor occurs on both sides of the inequality. -/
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

include hw py in
theoremₛ cost_at_bits (bits : fin n) (nw : M.MemberSubset n w) (fd : fin D)
    (dec : Decided_d M P X n) (u : pow U n) (a : Words_d M n X A) :
    Cost_d pairs w D X ↔ Upper_d pairs D A U := by
  obtain_dep ⟨l,hl,nl⟩ := ZF.finite_nat_bound_l pairs zf hw bits nw
  have scale m (hm : M.mem m w) (nm : M.MemberSubset n m) V B
      (v : pow V m) (b : Words_d M m X B) :
      Upper_d pairs D A U ↔ Upper_d pairs D B V := by
    obtainₛ G,gap := ⟪i ∈ m | i ∉ n⟫
    obtainₛ S,slots := ⟪𝒫(G)⟫
    obtainₛ J,sa := ⟪S × A⟫ using pairs
    obtainₛ K,su := ⟪S × U⟫ using pairs
    obtainₛ E,da := ⟪D × A⟫ using pairs
    obtainₛ F,se := ⟪S × E⟫ using pairs
    obtainₛ L,dj := ⟪D × J⟫ using pairs
    obtainₛ W,db := ⟪D × B⟫ using pairs
    have mw := (hw.isOrdinal kp).transitive.memberSubset hm
    obtain ⟨jb,bj⟩ := free_bits Z py mw nm gap dec a b slots sa
    obtain ⟨kv,vk⟩ := free_bits Z py mw nm gap
      (show Decided_d M P P n from fun _ _ _ e _ => e)
      (cube py nw u) (cube py mw v) slots su
    constructor
    · intro h
      exact ⟨W,db,trans Z (product Z db dj (refl Z D) bj)
        (trans Z (commute Z sa dj da se)
          (trans Z (product Z se su (refl Z S) (up Z h da)) kv))⟩
    intro h
    have fs := ZF.finite_power_l zf pairs hw
      (ZF.finite_subset_l pairs zf (show fin m from ⟨m,hm,refl Z m⟩)
        (Y := G) (fun i e => ((gap i).mp e).1)) slots
    have fa := ZF.finite_subset_l pairs zf (ZF.finite_power_l zf pairs hw bits u)
      (Y := A) (fun x e => (u x).mpr ((a x).mp e).2)
    exact ⟨E,da,divide Z hw (ZF.finite_product_l pairs zf hw fd fa da) fs
      ((slots G).mpr (fun _ e => e)) se su (trans Z (commute Z da se sa dj)
        (trans Z (product Z dj db (refl Z D) jb) (trans Z (up Z h db) vk)))⟩
  constructor
  · rintro ⟨k,hk,tail⟩
    obtain_dep ⟨m,hm,lm,km⟩ := join_nat Z hw hl hk
    obtainₛ V,v := ⟪𝒫(m)⟫
    obtain_dep ⟨B,b⟩ := words Z m X
    exact (scale m hm (fun i e => lm i (nl i e)) V B v b).mpr (tail m hm km V B v b)
  exact fun h => ⟨l,hl,fun m hm lm V B v b =>
    (scale m hm (fun i e => lm i (nl i e)) V B v b).mp h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
