import BookkeepingTasks
import PredictionAntichain
import NiceSupport

/-! Every small terminal subset is encountered by the ground schedule as a valid prefix name. The schedule works simultaneously for every generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
theoremₛ long (cof : M.IsCofinality pairs μ π) (lt : M.mem ν μ) :
    Prediction.Long Z ν π := by
  intro X size co
  obtain_dep ⟨i,hi,low⟩ := (ZF.small_subset_bounded_l pairs zf cof co.1 lt size).exists_bound
  obtain_dep ⟨j,hj,ij⟩ := co.2 i hi
  obtain_dep ⟨_,lim,_⟩ := cof.2.1
  rcases low j hj with eq | ji
  · exact KP.mem_irrefl_d kp i (eq ▸ ij)
  exact KP.mem_irrefl_d kp i ((lim.1.mem hi).transitive j ji _ ij)

variable (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (cof : M.IsCofinality pairs μ π)
    (lt : M.mem ν μ) (hd : ent π D F) (hv : ent π V G)
include hw sys fs cof lt hd hv

/-- The whole name, with all its original coefficients, is already
a simple name over every sufficiently late prefix. -/
theoremₛ localize (h : Nice_d pairs ν b D N r) :
    ∃ i, M.mem i π ∧ ∀ k, M.mem k π → M.mem i k →
      ∀ B, ent k B F → Simple_d M b B N r := by
  have on := cof.1.1.mem lt
  obtain_dep ⟨_,lim,_⟩ := cof.2.1
  obtain_dep ⟨A,sa,supp⟩ := Submatrix.support Z on h
  obtainₛ X,cut' := ⟪p ∈ A | p ∈ D⟫
  obtain_dep ⟨i,C,T,hi,hc,ht,xc⟩ := Prediction.capture_small Z hw sys fs lim hd hv on
    (long Z cof lt) (S := X) (fun p hp => ((cut' p).mp hp).2)
    (subset_size Z (fun p hp => ((cut' p).mp hp).1) sa)
  refine ⟨i,hi,?_⟩
  intro k hk ik B hb u hu
  obtain_dep ⟨_,R,_,hr⟩ := prefix_rows Z sys hd hk
  have link := sys.links i k C T B R hc ht hb hr ((lim.1.mem hk).transitive.memberSubset ik)
  obtain_dep ⟨s,p,hp,tag,ok⟩ := h.1 u hu
  exact ⟨s,p,link.mem p (xc p ((cut' p).mpr ⟨supp s p ⟨u,tag,hu⟩,hp⟩)),tag,ok⟩

theoremₛ reflected (cc : Ccc_d M pairs w D V D) (inf : M.IsInfiniteCardinal pairs w ν)
    (sn : card N ν) (dense : Dense_set_d M D V D U) (ue : M.MemberSubset U E)
    (plan : Book_d pairs b α μ ν π E N J g) (idx : M.mem ξ μ)
    (gen : Generic_d M D V D Ω) (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    {x : (large).Domain} (sub : (large).MemberSubset x (e N)) :
    ∃ k B R r, M.mem k π ∧ ent k B F ∧ ent k R G ∧ Task_d M J k ξ r ∧
      Simple_d M b B N r ∧ Qval_d M D V D Ω r x := by
  have st := sys.stages π D V hd hv
  have c : Ccc_d M pairs ν D V D := fun A ha => compose_size Z (cc A ha) inf.2
  obtain_dep ⟨r,nice,vr⟩ := onto_in Z st.order gen e chk full hw st.base inf c sn dense sub
  obtain_dep ⟨i,hi,tail⟩ := localize Z hw sys fs cof lt hd hv
    (enlarge Z (fun p hp => (dense.1 p hp).1) nice)
  obtain_dep ⟨k,hk,ik,task⟩ := plan.2.2.2.2 ξ idx r (enlarge Z ue nice) i hi
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hk
  exact ⟨k,B,R,r,hk,hb,hr,task,tail k hk ik B hb,vr⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
