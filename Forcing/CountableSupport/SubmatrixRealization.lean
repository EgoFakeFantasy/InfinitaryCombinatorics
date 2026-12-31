import SubmatrixTarget
import NiceValues
import SubmatrixEvaluation

/-! Realization of a ground cone as a cone on all new subsets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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

/-- The large stock quantifies over all nice names. Hence it
supplies a cutoff for every new challenge, even one whose original
name was not forced to be a subset by the top condition. -/
theoremₛ realize (gb : Ω b) (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (sn : card N ν)
    (p : Pool_d pairs ν b D N P) (q : Pool_d pairs ν b D L Q)
    {ψ : BinarySchema 1} (code : Test_d M ψ D V a P Q T)
    (cone : Cones.COB_d pairs P Q T S E) {c : (large).Domain} (va : Qval_d M D V D Ω a c) :
    RealCone_d (op) ψ c (e N) (e L) (e S) (e E) := by
  obtain_dep ⟨f,fn,after⟩ := cone
  obtain_dep ⟨X,px⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e N)
  obtain_dep ⟨Y,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e L)
  obtain_dep ⟨U,rel⟩ := graph C₀ ψ c X Y
  obtain_dep ⟨F,ff,read⟩ := evaluate Z O gen e chk full inj C₀ gb fn q py
  refine ⟨X,Y,U,px,py,rel,F,ff,fun x hx => ?_⟩
  obtain_dep ⟨t,nt,vt⟩ := onto Z O gen e chk full hw (gen.proper b gb).1 inf cc sn ((px x).mp hx)
  have tp := (p t).mpr nt
  obtain_dep ⟨i,hi,cutoff⟩ := after t tp
  refine ⟨e i,(image_member_l e inj full).mpr hi,fun z hz iz y hy zy => ?_⟩
  obtain ⟨j,hj,rfl⟩ := (full S z).mp hz
  have ij := (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 i j E).mpr iz
  obtain_dep ⟨s,js,vs⟩ := (read j hj y).mp zy
  have sq := fn.output_mem_of_pairMember js
  have yes := (code t tp s sq).mp (cutoff j hj ij s sq js)
  exact (rel x hx y hy).mpr (holds Z O gen yes va vt vs)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
