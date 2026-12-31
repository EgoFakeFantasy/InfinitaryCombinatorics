import MixedModes
import MixedFrame
import MixedValue

/-! Read the selected order in an arbitrary intermediate extension before applying the corresponding goodness theorem. -/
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
open Prediction

theoremₛ density_self (pre : Preord_d M P Q) (sz : card P μ) : Density pairs P Q μ :=
  ⟨P,⟨fun _ h => ⟨h,nz Z h⟩,fun p h n => ⟨p,⟨h,n,pre.1 p h⟩,h⟩⟩,sz⟩

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row

theoremₛ Frame.rm : M.mem ρ μ :=
  row.scale.im.1.1.transitive ν row.scale.vm ρ
    (row.scale.iv.1.1.transitive θ row.scale.tv ρ row.scale.rt)

theoremₛ Frame.passes (hd : ent i D F) (hv : ent i V G)
    (act : Action_d M w b μ ν θ ρ ℓ c A R t K J i D V N')
    (named : Named_d M D V b R N' t) (tar : Target_d pairs w κ)
    (mode : Mode pairs w μ ρ ℓ κ X) : Prediction.Sound Z w κ b X P D V N' := by
  intro Ω gen gb e chk full inj q₀ vq
  have st := row.sys.stages _ _ _ hd hv
  have O := st.order
  have ez := preserves_zfc_l O Z gen
  have hw := row.scale.hw
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have mem {a b} : M.mem a b → e a ∈ e b := (image_member_l e inj full).mpr
  have pre := (read_named Z O gen gb named (chk _ _ row.cp) vq (chk _ _ row.ct)).1
  have tar' := keep Z O gen gb e chk full inj ez hw (row.cc i D V hd hv) tar
  have full_size : (large).CardinalLessOrEqual (pairing ez) (e P) (e μ) := by
    obtain_dep ⟨f,hf⟩ := row.sp
    exact ⟨e f,image_injection_l e inj full hf⟩
  apply fits ez nat (mem row.scale.lr) (mem (Frame.rm Z row)) tar'
    (image_mode Z ez e inj full hw mode) pre
  rcases act with ed | dom | rand | loc | idle
  · obtain_dep ⟨_,_,_,_,_,_,res⟩ := read_large Z O gen gb e chk ez row.cp vq ed
    exact .inr (.inr ⟨density_self ez pre full_size,res.1⟩)
  · obtain_dep ⟨_,_,_,_,_,_,_,tag',res⟩ := read_small Z O gen gb e chk ez row.cp vq row.ct dom
    exact .inr (.inr ⟨density_self ez pre full_size,(Restricted.hechler_solution ez nat tag' res).1⟩)
  · obtain_dep ⟨_,_,_,_,_,_,_,tag',res⟩ := read_small Z O gen gb e chk ez row.cp vq row.ct rand
    have facts := Random.solution ez tag' res nat
    exact .inr (.inl ⟨facts.2,facts.1⟩)
  · obtain_dep ⟨_,_,_,_,_,_,_,tag',res⟩ := read_small Z O gen gb e chk ez row.cp vq row.ct loc
    exact .inl (Restricted.loc_solution ez tag' res)
  obtain_dep ⟨U,du,sz⟩ := row.dense
  obtain_dep ⟨f,hf⟩ := compose_size Z sz row.scale.il.2
  have eq := qval_unique_l vq (chk _ _ (show Check_d M b Q₀ N' from idle.2.2.2.2.symm ▸ row.ck))
  subst q₀
  exact .inl ⟨e U,image_dense Z ez e inj full du,e f,image_injection_l e inj full hf⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
