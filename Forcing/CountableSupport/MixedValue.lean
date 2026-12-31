import MixedAction

/-! Read the scheduled family and the order on the same labels inside the actual prefix extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (gb : Ω b) (e : M.Domain → (large).Domain)
    (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v))
    (ez : (large).Models ZFC) (cp : Check_d M b P R)
    {q₀ : (large).Domain} (vq : Qval_d M D V D Ω N' q₀)
include O gen gb chk cp vq

theoremₛ read_large (step : LargeStep_d M w b μ ν R J i D V N') :
    ∃ r, Task_d M J i ν r ∧ ∃ x₀ s₀, Qval_d M D V D Ω r x₀ ∧
      Decode_d (pairing ez) (e w) (e ν) x₀ s₀ ∧
      Eventual.Realizes_d (pairing ez) (e w) (e μ) (e P) s₀ q₀ := by
  obtain_dep ⟨r,k,l,m,d,task,ck,cl,cm,data,law⟩ := step
  obtain_dep ⟨x₀,vr⟩ := name_value_l (R := V) (z := D) (U := Ω) data.1
  obtain_dep ⟨s₀,vd⟩ := name_value_l (R := V) (z := D) (U := Ω) data.2.1
  exact ⟨r,task,x₀,s₀,vr,read Z ck cl O gen gb e chk ez data vr vd,
    Eventual.read_stage Z O gen gb e chk ez ck cm cp vd vq law⟩

theoremₛ read_small {ψ₀ : BinarySchema 1}
    (ct : Check_d M b o t) (step : SmallStep_d M ψ₀ w b θ ξ c A R t J i D V N') :
    ∃ r, Task_d M J i ξ r ∧ ∃ x₀ s₀ a₀, Qval_d M D V D Ω r x₀ ∧
      Decode_d (pairing ez) (e w) (e ξ) x₀ s₀ ∧ Matrix.Triple_d (large) a₀ (e c) (e ξ) s₀ ∧
      Small.Solution_d (pairing ez) ψ₀ (e w) (e θ) (e P) (e o) (e A) a₀ q₀ := by
  obtain_dep ⟨r,k,l,m,d,a,y,z,task,ck,cl,cm,cy,cz,data,code,law⟩ := step
  obtain_dep ⟨x₀,vr⟩ := name_value_l (R := V) (z := D) (U := Ω) data.1
  obtain_dep ⟨s₀,vd⟩ := name_value_l (R := V) (z := D) (U := Ω) data.2.1
  obtain_dep ⟨u,pu,pa⟩ := code
  have na := nkpair_name_l M zf (qval_name_l (chk _ _ cz))
    (nkpair_name_l M zf (qval_name_l (chk _ _ cl)) data.2.1 pu) pa
  obtain_dep ⟨a₀,va⟩ := name_value_l (R := V) (z := D) (U := Ω) na
  exact ⟨r,task,x₀,s₀,a₀,vr,read Z ck cl O gen gb e chk ez data vr vd,
    tag_value Z O gen ⟨u,pu,pa⟩ (chk _ _ cz) (chk _ _ cl) vd va,
    Small.read_stage Z O gen gb e chk ez ck cm cp ct cy va vq law⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
