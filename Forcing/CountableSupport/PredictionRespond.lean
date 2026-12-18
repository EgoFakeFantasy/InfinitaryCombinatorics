import PredictionJoint

/-! Read a dense table on the successor as legal responses to every label in the prefix extension. The label order may be new. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
variable (M : Structure.{u}) in
set_predicate Available_d / available_m (w κ b t P L D V B R W α A f d n z p) in M :=
  ⟪∃ x ∈ P, Press_d(D,V,b,W,p,x,z) ∧ ∃ q ∈ B,
    Matrix.slotAt_sat_l(α,b,t,p,x,q) ∧ Move_d(w,κ,b,t,P,L,B,R,A,f,d,n,q)⟫

variable (ext : Extension pairs α β b t P D V B R W)
include ext
variable (control : Controls_d M w κ b t P L B R A f d k)
include control

theoremₛ available (gen : Generic_d M D V D Ω)
    (hn : M.mem n w) (kn : M.mem k n) (hz : M.mem z P) :
    ∃ p, Ω p ∧ Available_d M w κ b t P L D V B R W α A f d n z p := by
  obtainₛ S,cut := ⟪p ∈ D | Available_d(w,κ,b,t,P,L,D,V,B,R,W,α,A,f,d,n,z,p)⟫
  obtain_dep ⟨v,gv⟩ := gen.inhabited
  obtain_dep ⟨p,gp,ps⟩ := gen.meets v gv S (by
    intro r hr
    obtain_dep ⟨_,ca,named,next⟩ := ext.factor
    obtain_dep ⟨u,hu,tag⟩ := slot Z ext.row ca next hr.1 hz
    obtain_dep ⟨y,hy,yu,move⟩ := control n hn kn u hu
    obtain_dep ⟨s,x,q,hs,hx,hq,slot',qy⟩ := slot_dense Z ext.row ca next named hy
    obtain ⟨sr,press⟩ := (ext.edge Z hs hr.1 hx hz slot' tag).mp
      (ext.ran.order.trans _ _ _ hq hy hu qy yu)
    exact ⟨s,⟨hs,nz Z hs,sr⟩,(cut _).mpr ⟨hs,x,hx,press,q,hq,slot',
      move_down ext.ran.order hy hq qy move⟩⟩)
  exact ⟨p,gp,((cut p).mp ps).2⟩

variable (gen : Generic_d M D V D Ω)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    {Q₀ : (large).Domain} (vq : Qval_d M D V D Ω W Q₀)
include gen chk full vq
variable (ez : (large).Models ZFC) (inj : Function.Injective e₀)
include ez inj

theoremₛ responds (sub : M.MemberSubset κ α)
    (nf : CoordinateName_d M α P b t D S) {H₀ h₀ : (large).Domain}
    (vf : Qval_d M D V D Ω S H₀)
    (act : ∀ i, M.mem i κ → ∀ x, M.mem x P →
      (Entry_d (large) (e₀ i) (e₀ x) h₀ ↔ ∃ s, Ω s ∧ Attached_d M α b t B R f i x s)) :
    Responds_d (large) (e₀ w) (e₀ κ) (e₀ P) Q₀ (e₀ A) (e₀ L) H₀ h₀ (e₀ d) (e₀ k) := by
  have mem {x y} : (large).mem (e₀ x) (e₀ y) ↔ M.mem x y := image_member_l e₀ inj full
  intro n' hn' kn z' hz'
  obtain ⟨n,hn,rfl⟩ := (full w n').mp hn'
  obtain ⟨z,hz,rfl⟩ := (full P z').mp hz'
  obtain_dep ⟨r,gr,x,hx,press,a,ha,slot',y,my,ok⟩ :=
    available Z ext control gen hn (mem.mp kn) hz
  have le := (press_iff Z ext.row.order ext.row.base gen e₀ chk vq).mpr ⟨r,gr,press⟩
  refine ⟨e₀ x,mem.mpr hx,le,e₀ y,(image_mark Z ez e₀ inj full).mpr my,?_⟩
  intro i' hi' u' hu' iu compat m' hm' digit
  obtain ⟨i,hi,rfl⟩ := (full κ i').mp hi'
  obtain ⟨u,hu,rfl⟩ := (full P u').mp hu'
  obtain ⟨m,hm,rfl⟩ := (full w m').mp hm'
  obtain_dep ⟨s,gs,c,hc,tag,q,hq,iq,cq⟩ := (act i hi u hu).mp iu
  obtain_dep ⟨p,gp,say⟩ := (digit_iff Z ext.row gen ez e₀ chk full inj nf vf (sub i hi)).mp digit
  obtain_dep ⟨v,hv,vp,va,vc⟩ := Prediction.join Z ext gen e₀ chk full vq gp gr gs hx hu slot' tag compat
  have hp := (gen.proper _ gp).1
  exact mem.mpr (ok i hi q hq iq v hv va (ext.ran.order.trans _ _ _ hv hc hq vc cq)
    m hm (says_down ext.ran.order (ext.link.mem _ hp) hv vp
      (says_lift (of_link Z ext.link) hp say)))

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
