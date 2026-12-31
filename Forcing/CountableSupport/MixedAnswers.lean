import MixedSections
import RestrictedGeneric
import RestrictedRandomGeneric
import MixedLaw
import MixedEstimates
import MixedFactor

/-! Solve every terminal family of the designated size in the same extension. A scheduled valid code cannot take the fallback branch. -/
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
local_alias "prior" => extension_l M zf B' R' B' (fun a => M.mem a B' ∧ Ω a)
local_alias "partG" => fun a => M.mem a B' ∧ Ω a

def Answer (I₀ : kpair_convention_l.Interpretation M) (w c S : M.Domain)
    (ed dom rand loc : Prop) : Prop :=
  (ed ∧ Eventual.Different_d I₀ w S) ∨
  (dom ∧ Restricted.Bound_d I₀ w S) ∨
  (rand ∧ Random.Avoidance_d I₀ w c S) ∨
  (loc ∧ Restricted.Capture_d I₀ w S)

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk full inj ez

theoremₛ Frame.answers (kind : ξ = ν ∨ ξ = θ ∨ ξ = ρ ∨ ξ = ℓ)
    {Y₁ : (large).Domain} (size : (large).CardinalLessOrEqual (pairing ez) Y₁ (e ξ))
    (real : ∀ f, f ∈ Y₁ → (large).IsSetFunctionFromTo (pairing ez) f (e w) (e w)) :
    ∃ s, Includes (large) s Y₁ ∧
      Answer (pairing ez) (e w) (e c) s (ξ = ν) (ξ = θ) (ξ = ρ) (ξ = ℓ) := by
  have hw := row.scale.hw
  have idx : M.MemberSubset ξ ν := by
    have tv := row.scale.iv.1.1.transitive.memberSubset row.scale.tv
    have rt := row.scale.it.1.1.transitive.memberSubset row.scale.rt
    have lr := row.scale.ir.1.1.transitive.memberSubset row.scale.lr
    rcases kind with rfl | rfl | rfl | rfl
    · exact fun _ h => h
    · exact tv
    · exact fun _ h => tv _ (rt _ h)
    exact fun _ h => tv _ (rt _ (lr _ h))
  have ix : M.mem ξ μ := by
    have rm := Frame.rm Z row
    have trans := row.scale.im.1.1.transitive
    rcases kind with e' | e' | e' | e'
    · exact e'.symm ▸ row.scale.vm
    · exact e'.symm ▸ trans _ row.scale.vm _ row.scale.tv
    · exact e'.symm ▸ rm
    exact e'.symm ▸ trans _ rm _ row.scale.lr
  obtain_dep ⟨U,ue,dense,_⟩ := Frame.density Z row hd hv
  obtain_dep ⟨i,B',R',r,hi,hb,hr,task,simple,x₁,vr,sections⟩ :=
    Bookkeeping.family Z hw row.sys row.fs row.len.2.1 row.scale.vm hd hv (row.cc _ _ _ hd hv)
      row.scale.iv row.box row.rect dense ue row.plan ix idx gen e chk full inj ez size real
  obtain_dep ⟨N',pick,act⟩ := row.hist _ hi _ _ hb hr
  obtain_dep ⟨ι,h,φ,vals,all,one,align,q₀,H₀,vq,sub,filter⟩ :=
    Frame.factor Z row hd hv gen e chk hi hb hr pick
  have st := row.sys.stages i B' R' hb hr
  have gb := at_top st.order st.base st.top h.generic
  have nat := image_omega_kp_l φ one all zf (ZF.modelsKP (ZFC.models_zf_l h.zfc)) hw
  have big {ζ} (inf : M.IsInfiniteCardinal pairs w ζ) :=
    ccc_infinite_cardinal_l st.order Z h.generic hw (row.cc _ _ _ hb hr) inf gb φ one all vals
  have link {ζ v} {x₀ s₀ : (prior).Domain} (other : Task_d M J i ζ v)
      (vv : Qval_d M B' R' B' partG v x₀)
      (data : Decode_d (pairing h.zfc) (φ w) (φ ζ) x₀ s₀) :=
    Frame.include_task Z row ez real task vr sections h align other vv data
  rw [← align w,← align c]
  rcases act with ed | dom | rand | loc | idle
  · obtain_dep ⟨_,other,_,s₀,vv,data,_,D₀,rows,sd,order'⟩ :=
      read_large Z st.order h.generic gb φ vals h.zfc row.cp vq ed
    have a := link other vv data
    obtain_dep ⟨x,fx,win⟩ := Eventual.generic h.zfc ez ι h.injective h.full nat
      ((image_member_l φ one all).mpr row.scale.target.2)
      (Eventual.image_stock Z h.zfc φ one all hw nat row.labels) order' rows sub filter
    refine ⟨ι s₀,a.2,.inl ⟨a.1,x,fx,?_⟩⟩
    intro j f jf
    obtain_dep ⟨k,y,⟨u,tag',hu⟩,rfl,rfl⟩ := image_entry_pull_l
      (ZF.modelsKP (ZFC.models_zf_l h.zfc)) ez.1 ι h.injective h.full jf
    exact win k y ⟨u,tag',sd _ hu⟩
  · obtain_dep ⟨_,other,_,s₀,_,vv,data,tag',res⟩ :=
      read_small Z st.order h.generic gb φ vals h.zfc row.cp vq row.ct dom
    have a := link other vv data
    exact ⟨ι s₀,a.2,.inr (.inl ⟨a.1,Restricted.hechler_generic h.zfc ez ι h.injective h.full
      nat (big row.scale.it) data.1 tag' sub filter res⟩)⟩
  · obtain_dep ⟨_,other,_,s₀,_,vv,data,tag',res⟩ :=
      read_small Z st.order h.generic gb φ vals h.zfc row.cp vq row.ct rand
    have a := link other vv data
    obtain_dep ⟨x,xw,win⟩ := Random.generic h.zfc ez ι h.injective h.full nat
      (RandomCode.image_alphabet Z h.zfc φ one all hw nat row.alpha) tag' res sub filter
    refine ⟨ι s₀,a.2,.inr (.inr (.inl ⟨a.1,x,xw,?_⟩))⟩
    intro j f jf
    obtain_dep ⟨k,y,ky,rfl,rfl⟩ := image_entry_pull_l
      (ZF.modelsKP (ZFC.models_zf_l h.zfc)) ez.1 ι h.injective h.full jf
    exact win k y ky
  · obtain_dep ⟨_,other,_,s₀,_,vv,data,tag',res⟩ :=
      read_small Z st.order h.generic gb φ vals h.zfc row.cp vq row.ct loc
    have a := link other vv data
    exact ⟨ι s₀,a.2,.inr (.inr (.inr ⟨a.1,Restricted.loc_generic h.zfc ez ι h.injective h.full
      nat (big row.scale.il) data.1 tag' sub filter res⟩))⟩
  have ready : Ready_d M J i B' ξ := ⟨r,task,simple_name Z st.base simple⟩
  exfalso
  rcases kind with rfl | rfl | rfl | rfl
  · exact idle.1 ready
  · exact idle.2.1 ready
  · exact idle.2.2.1 ready
  exact idle.2.2.2.1 ready

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
