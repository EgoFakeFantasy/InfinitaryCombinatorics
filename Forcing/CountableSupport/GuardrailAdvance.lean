import GuardrailCoordinate
import GuardrailCommon

/-! Read the compatible coordinate and simultaneous old hits back into the ground order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
section
variable (M : Structure.{u})

set_predicate Slide_d / slide_m (D V b W P S A k p) in M :=
  ⟪∃ r ∈ D, entry_sat_l(r,p,V) ∧ ∃ z ∈ P,
    ∀ y ∈ A, Accepts_d(D,V,b,W,P,S,k,z,y,r)⟫

set_predicate Advance_d / advance_m (w D V b W P T S A n p x) in M :=
  ⟪∃ k ∈ w, n ∈ k ∧ ∃ r ∈ D, entry_sat_l(r,p,V) ∧
    (∀ y ∈ A, Bounding.mark_sat_l(T,y,k,r)) ∧ ∃ z ∈ P, Press_d(D,V,b,W,r,z,x) ∧
    ∀ y ∈ A, Accepts_d(D,V,b,W,P,S,k,z,y,r)⟫
end

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e₀ a))
    (inj : Function.Injective e₀)
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    {G₀ Q₀ : (large).Domain} (read : ∀ x, x ∈ G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)
    (vq : Qval_d M D V D Ω W Q₀)
    (ez : (large).Models ZFC) (nat : (large).IsOmega (e₀ w))
variable (hb : M.mem b D) (nw : Name_d M D W)
    (single : Single_d M w X P S) (ax : M.MemberSubset A X) (fa : fin w A)
    {U₀ : (large).Domain}
    (coord : Coordinate_d (pairing ez) (e₀ w) (e₀ X) (e₀ R) (e₀ S) (e₀ P) Q₀ U₀)
include O gen chk inj full read vq ez nat hb nw single ax fa coord

theoremₛ from_prefix (gp : Ω p) (hk : M.mem k w) : Slide_d M D V b W P S A k p := by
  have mem {a c} : (large).mem (e₀ a) (e₀ c) ↔ M.mem a c := image_member_l e₀ inj full
  obtain_dep ⟨m,hm,f,hf⟩ := fa
  obtain_dep ⟨a,ha,ok⟩ := (coord (e₀ A) (by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := (full A i).mp hi
    exact mem.mpr (ax y hy)) ⟨e₀ m,mem.mpr hm,e₀ f,image_injection_l e₀ inj full hf⟩).1
      (e₀ k) (mem.mpr hk)
  obtain ⟨x,hx,rfl⟩ := (full P a).mp ha
  obtain_dep ⟨r,gr,all⟩ := trials Z O gen e₀ chk inj full read vq ez nat
    hb nw single ax ⟨m,hm,f,hf⟩ hk ok
  obtain_dep ⟨s,gs,sp,sr⟩ := gen.directed p r gp gr
  have hs := (gen.proper s gs).1
  exact ⟨s,hs,sp,x,hx,fun y hy z hz mark =>
    press_down Z O hb nw (gen.proper r gr).1 hs sr (all y hy z hz mark)⟩

theoremₛ from_limit (charged : Charged_d (pairing ez) (e₀ w) (e₀ X) (e₀ L) (e₀ T) G₀ U₀)
    (dt : Persistent_d M D V T) (gp : Ω p) (hx : M.mem x P)
    (active : ∀ y, M.mem y A → ent y p L ∧
      ∀ z, M.mem z P → ent y z R → Press_d M D V b W p x z)
    (hn : M.mem n w) : Advance_d M w D V b W P T S A n p x := by
  have mem {a c} : (large).mem (e₀ a) (e₀ c) ↔ M.mem a c := image_member_l e₀ inj full
  obtain_dep ⟨m,hm,f,hf⟩ := fa
  obtain_dep ⟨B,hB,improve⟩ := (coord (e₀ A) (by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := (full A i).mp hi
    exact mem.mpr (ax y hy)) ⟨e₀ m,mem.mpr hm,e₀ f,image_injection_l e₀ inj full hf⟩).2
      (e₀ x) (mem.mpr hx) (roots Z O gen e₀ chk inj full vq hb gp (fun y hy => (active y hy).2))
  obtain_dep ⟨k,hk,nk,kb,s,gs,sp,hit⟩ := synchronize_at Z ez e₀ inj full O gen read nat
    charged ax ⟨m,hm,f,hf⟩ dt gp (fun y hy => (active y hy).1) hB hn
  obtain_dep ⟨a,ha,le,ok⟩ := improve (e₀ k) kb
  obtain ⟨z,hz,rfl⟩ := (full P a).mp ha
  obtain_dep ⟨r,gr,all⟩ := trials Z O gen e₀ chk inj full read vq ez nat
    hb nw single ax ⟨m,hm,f,hf⟩ hk ok
  obtain_dep ⟨q,gq,press⟩ := (press_iff Z O hb gen e₀ chk vq).mp le
  obtain_dep ⟨u,gu,us,ur⟩ := gen.directed s r gs gr
  obtain_dep ⟨v,gv,vu,vq'⟩ := gen.directed u q gu gq
  have hd {p} (h : Ω p) := (gen.proper p h).1
  have vs := O.trans v u s (hd gv) (hd gu) (hd gs) vu us
  have vr := O.trans v u r (hd gv) (hd gu) (hd gr) vu ur
  refine ⟨k,hk,nk,v,hd gv,O.trans v s p (hd gv) (hd gs) (hd gp) vs sp,?_,z,hz,
    press_down Z O hb nw (hd gq) (hd gv) vq' press,fun y hy c hc mark =>
    press_down Z O hb nw (hd gr) (hd gv) vr (all y hy c hc mark)⟩
  intro y hy
  obtain_dep ⟨a,tag,edge⟩ := hit y hy
  exact ⟨a,tag,dt s (hd gs) v (hd gv) vs a edge⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
