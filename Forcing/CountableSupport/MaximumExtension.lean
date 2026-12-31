import DiagramAssertion
import MaximumTargets

/-! Read all strict inequalities and all ten cardinal values in one extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Maximum_d / maximum_m () in M using I :=
  ⟪∃ w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇, Strict_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇) ∧
    Chart_d(w,γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇)⟫

noncomputable def maximum : Sentence := ⟨maximum_m,maximum_m_freeClosed⟩

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))


omit full inj in
theoremₛ read_chart (gb : Ω b) (all : ForcesChart_d (M := M) D V b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) :
    Chart_d (op) (e w) (e γ) (e ℓ₀) (e ℓ₁) (e ℓ₂) (e ℓ₃) (e ℓ₄) (e ℓ₅) (e ℓ₆) (e ℓ₇) := by
  have hb := (gen.proper b gb).1
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb γ
  obtain_dep ⟨r₀,cr₀,_⟩ := zf_check_l M zf hb ℓ₀
  obtain_dep ⟨r₁,cr₁,_⟩ := zf_check_l M zf hb ℓ₁
  obtain_dep ⟨r₂,cr₂,_⟩ := zf_check_l M zf hb ℓ₂
  obtain_dep ⟨r₃,cr₃,_⟩ := zf_check_l M zf hb ℓ₃
  obtain_dep ⟨r₄,cr₄,_⟩ := zf_check_l M zf hb ℓ₄
  obtain_dep ⟨r₅,cr₅,_⟩ := zf_check_l M zf hb ℓ₅
  obtain_dep ⟨r₆,cr₆,_⟩ := zf_check_l M zf hb ℓ₆
  obtain_dep ⟨r₇,cr₇,_⟩ := zf_check_l M zf hb ℓ₇
  let ρ : Env M 10 := ⟨Surface.sp_cons r₇ (Surface.sp_cons r₆ (Surface.sp_cons r₅
    (Surface.sp_cons r₄ (Surface.sp_cons r₃ (Surface.sp_cons r₂
    (Surface.sp_cons r₁ (Surface.sp_cons r₀ (Surface.sp_cons r
    (Surface.sp_cons s Fin.elim0))))))))),fun _ => D⟩
  let ξ : Env (large) 10 := ⟨Surface.sp_cons (e ℓ₇) (Surface.sp_cons (e ℓ₆) (Surface.sp_cons (e ℓ₅)
    (Surface.sp_cons (e ℓ₄) (Surface.sp_cons (e ℓ₃) (Surface.sp_cons (e ℓ₂)
    (Surface.sp_cons (e ℓ₁) (Surface.sp_cons (e ℓ₀) (Surface.sp_cons (e γ)
    (Surface.sp_cons (e w) Fin.elim0))))))))),fun _ => e D⟩
  have sat := (forcing_closed_truth_l zf O gen chartBody chartClosed ρ ξ
    (Fin.cases (chk ℓ₇ r₇ cr₇) (Fin.cases (chk ℓ₆ r₆ cr₆)
      (Fin.cases (chk ℓ₅ r₅ cr₅) (Fin.cases (chk ℓ₄ r₄ cr₄)
      (Fin.cases (chk ℓ₃ r₃ cr₃) (Fin.cases (chk ℓ₂ r₂ cr₂)
      (Fin.cases (chk ℓ₁ r₁ cr₁) (Fin.cases (chk ℓ₀ r₀ cr₀)
      (Fin.cases (chk γ r cr) (Fin.cases (chk w s cs) (fun i => Fin.elim0 i)))))))))))).mp
    ⟨b,gb,all s r r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ cs cr cr₀ cr₁ cr₂ cr₃ cr₄ cr₅ cr₆ cr₇ b hb (nz Z hb)⟩
  exact (chart_sat_l (op) C₀.1 ξ (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat

theoremₛ read_strict (gb : Ω b) (lt : Strict_d M w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇)
    (all : ForcesChart_d (M := M) D V b w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) : Maximum_d (op) := by
  obtain ⟨a,b₀,c,d,f,g,h,i,j⟩ := lt
  have mem {x y} : M.mem x y → e x ∈ e y := (image_member_l e inj full).mpr
  exact ⟨e w,e γ,e ℓ₀,e ℓ₁,e ℓ₂,e ℓ₃,e ℓ₄,e ℓ₅,e ℓ₆,e ℓ₇,
    ⟨mem a,mem b₀,mem c,mem d,mem f,mem g,mem h,mem i,mem j⟩,read_chart Z O gen e chk C₀ gb all⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
