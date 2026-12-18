import DiagramExtension

/-! A single forcing assertion with the ten checked parameters in the signature of the chart. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
local_alias "order" => Cond_order_d M
variable {Ω : M.Domain → Prop}
local_alias "large" => extension_l M zf D V D Ω

noncomputable def chartBody : Formula 1 10 :=
  chart_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theorem chartClosed : chartBody.FreeClosed :=
  chart_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

variable (hE : Extensional M) in
attribute [local simp] chartClosed in
set_predicate ForcesChart_d / forcesChart_m (D V b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using hE :=
  ⟪∀ s r r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇,
    check_sat_l(b,w,s) → check_sat_l(b,γ,r) → check_sat_l(b,ℓ₀,r₀) →
    check_sat_l(b,ℓ₁,r₁) → check_sat_l(b,ℓ₂,r₂) → check_sat_l(b,ℓ₃,r₃) →
    check_sat_l(b,ℓ₄,r₄) → check_sat_l(b,ℓ₅,r₅) → check_sat_l(b,ℓ₆,r₆) →
    check_sat_l(b,ℓ₇,r₇) →
    force_all_anchor_sat_l[⟨chartBody,chartClosed⟩]
      (rowₛ[r₇,r₆,r₅,r₄,r₃,r₂,r₁,r₀,r,s],D,V,D)⟫

include Z in
theoremₛ forces_chart (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (params : Layout_d pairs w N c h)
    (bv : M.MemberSubset ℓ₃ ℓ₀) (nd : M.MemberSubset ℓ₁ ℓ₂)
    (res : Result_d (M := M) difference domination avoidance localization D V b
      w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ w N N w N c N w h N N) :
    ForcesChart_d (M := M) D V b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ := by
  intro s r r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ cs cr cr₀ cr₁ cr₂ cr₃ cr₄ cr₅ cr₆ cr₇ p hp ne
  have name {v t} (a : Check_d M b v t) := check_name_l M (check_range_l M zf) hb a
  let ρ : Env M 10 := ⟨Surface.sp_cons r₇ (Surface.sp_cons r₆ (Surface.sp_cons r₅
    (Surface.sp_cons r₄ (Surface.sp_cons r₃ (Surface.sp_cons r₂
    (Surface.sp_cons r₁ (Surface.sp_cons r₀ (Surface.sp_cons r
    (Surface.sp_cons s Fin.elim0))))))))),fun _ => D⟩
  apply forces_countable_l O zf enum surj chartBody chartClosed ρ
    (Fin.cases (name cr₇) (Fin.cases (name cr₆) (Fin.cases (name cr₅)
      (Fin.cases (name cr₄) (Fin.cases (name cr₃) (Fin.cases (name cr₂)
      (Fin.cases (name cr₁) (Fin.cases (name cr₀) (Fin.cases (name cr)
      (Fin.cases (name cs) (fun i => Fin.elim0 i))))))))))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  apply (chart_sat_l (pairing ez) ez.1 ξ (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change Chart_d (pairing ez) (ξ.bound 9) (ξ.bound 8) (ξ.bound 7) (ξ.bound 6) (ξ.bound 5)
    (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [qval_unique_l (val 9) (chk w s cs), qval_unique_l (val 8) (chk γ r cr),
    qval_unique_l (val 7) (chk ℓ₀ r₀ cr₀), qval_unique_l (val 6) (chk ℓ₁ r₁ cr₁),
    qval_unique_l (val 5) (chk ℓ₂ r₂ cr₂), qval_unique_l (val 4) (chk ℓ₃ r₃ cr₃),
    qval_unique_l (val 3) (chk ℓ₄ r₄ cr₄), qval_unique_l (val 2) (chk ℓ₅ r₅ cr₅),
    qval_unique_l (val 1) (chk ℓ₆ r₆ cr₆), qval_unique_l (val 0) (chk ℓ₇ r₇ cr₇)]
  exact extension_chart Z O gen e chk full inj ez gb params bv nd res

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
