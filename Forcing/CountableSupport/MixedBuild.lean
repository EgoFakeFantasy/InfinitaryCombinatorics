import MixedFrame
import MixedContinuation

/-! Construct a single finite-support mixed iteration, including every order name, from the ground cardinal arithmetic. -/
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
theoremₛ build_frame (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (scale : Sizes pairs w α μ ν θ ρ ℓ) (alpha : RandomCode.Alphabet_d pairs w c)
    (box : prod N w w) :
    ∃ b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G,
      Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G := by
  have hw := scale.hw
  have vm := scale.im.1.1.transitive.memberSubset scale.vm
  have tv := scale.iv.1.1.transitive.memberSubset scale.tv
  have rt := scale.it.1.1.transitive.memberSubset scale.rt
  have lr := scale.ir.1.1.transitive.memberSubset scale.lr
  have ma := scale.nxt.1.transitive.memberSubset
    ((scale.nxt.2 μ scale.im.1.1).mpr (reflexive_size Z μ))
  have sm := ZF.exists_inclusionInjection zf pairs ma
  have big : M.IsInfiniteCardinal pairs w α :=
    ⟨(ZFC.hartogs_regular_l pairs Z hw scale.im scale.nxt).1,compose_size Z scale.im.2 sm⟩
  obtain_dep ⟨π,δ,len⟩ := Bookkeeping.length Z hw scale.target big ma
  have tm := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset θ μ from fun i hi => vm i (tv i hi))
  obtain_dep ⟨P,o,Y,A,H,W,kit,sel,fam,sp,sy,_⟩ :=
    Eventual.prepare Z hw scale.target scale.it tm scale.vm
      (smaller Z hw scale.im scale.cap scale.iv.2) scale.nxt len.2.2.2.2.1
  obtain_dep ⟨b,_,_,empty,zero,_⟩ := row_zero_l M zf
  obtain_dep ⟨E,T,Q,B,tables⟩ := fixed Z b kit.2.1.1 fam sel
  obtainₛ L,rect := ⟪ν × N⟫ using pairs
  have sn := ZF.infinite_product_l pairs zf hw scale.iv scale.iv.2 scale.iv.2 box
  have sl := ZF.infinite_product_l pairs zf hw scale.iv (reflexive_size Z ν) sn rect
  have sv := ZF.exists_inclusionInjection zf pairs vm
  obtain_dep ⟨J,g,plan⟩ := Bookkeeping.book Z hw big scale.target.1 sm scale.iv
    (successor_capacity Z hw scale.im scale.vm scale.cap scale.nxt) len
    (compose_size Z sp sm) tables.2.2.1 (compose_size Z sl (compose_size Z sv sm))
  have wt := hw.subset_limitOrdinal kp
    (ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw) scale.it)
  obtain_dep ⟨X,V,u,f,Q₀,L₀,spec,pre,top',pr,letters⟩ := Small.cohen Z hw wt kit
  have sx := cohen_countable Z hw spec
  obtain_dep ⟨U,du,su⟩ := Small.dense Z pr pre
  obtain_dep ⟨R,cp,_⟩ := zf_check_l M zf zero.base P
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf zero.base o
  obtain_dep ⟨K,ck,_⟩ := zf_check_l M zf zero.base Q₀
  obtain_dep ⟨a,params⟩ := parameters Z w b μ ν θ ρ ℓ c A R t K J
  have cont := extend Z enum onto hw scale.im.1.1 vm scale.it scale.ir scale.il rt
    (fun i hi => rt i (lr i hi)) alpha kit tables cp ct pr pre top'
    (countable_linked Z pre sx) ck params len.2.2.1
  obtain_dep ⟨S,F,G,log,it,loaded,_,cc,along⟩ :=
    finish Z hw empty plan.2.2.1.1.1 len.2.2.1 tables cont
  exact ⟨b,π,δ,L,P,o,Y,A,H,W,E,T,Q,B,J,g,R,t,K,Q₀,L₀,S,F,G,
    kit.1,scale,alpha,box,rect,len,sp,sy,tables,plan,cp,ct,ck,Small.preorder Z pr pre,
    Small.terminal Z pr top',letters,⟨U,du,compose_size Z su sx⟩,it.1,it.2.1,loaded,cc,along,
    history Z hw params log it⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
