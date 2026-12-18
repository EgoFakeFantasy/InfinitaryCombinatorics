import PredictionRespond

/-! Reflect a proposed obstruction through a genuine two-step extension by pulling active attachments to the prefix. The prefix ccc is used before invoking the local preservation theorem. -/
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
/-- Each comparison is made with the actual value of the named order.
Only the label set is fixed in advance. -/
def Sound (w κ b A P D V W : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → Ω b →
    ∀ (e₀ : M.Domain → (large).Domain),
      (∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a)) →
      (∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y) → Function.Injective e₀ →
      ∀ Q₀, Qval_d M D V D Ω W Q₀ → Good_d (large) (e₀ w) (e₀ κ) (e₀ A) (e₀ P) Q₀

variable (ext : Extension pairs α β b t P D V B R W)
include ext

theoremₛ successor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (target : Target_d pairs w κ) (cc : Ccc_d M pairs w D V D) (sub : M.MemberSubset κ α)
    (legal : Alphabet_d M w A) (prev : Resists_d M w κ b t P L D V A)
    (pass : Sound Z w κ b A P D V W) :
    Resists_d M w κ b t P L B R A := by
  intro d hd k hk f bad block
  obtain_dep ⟨Ω,gen,tail⟩ := trail_generic Z ext enum onto target cc bad
  have O := ext.row.order
  obtain_dep ⟨r,gr⟩ := gen.inhabited
  have gb := gen.upward r b gr ext.row.base (ext.row.top _ (gen.proper r gr).1)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  have mem {x y} : (large).mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf ext.row.base
  obtain_dep ⟨G₀,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
  obtain_dep ⟨_,_,named,_⟩ := ext.factor
  obtain_dep ⟨Q₀,vq⟩ := name_value_l (R := V) (z := D) (U := Ω) named.2.1
  obtain_dep ⟨S,nf⟩ := coordinate_name Z ext.row.base α P t
  obtain_dep ⟨H₀,vf⟩ := name_value_l (R := V) (z := D) (U := Ω) nf.1
  have ok := resist_at Z ext.row gen ez e chk full inj nf vf sub legal prev
  obtain_dep ⟨T,table⟩ := trail Z κ α b t P D B R f
  obtain_dep ⟨h,act⟩ := active_relation Z ez e inj full gen (gname_value_l zf O gen name vg e chk) table
  have co : Flood_d (large) (e κ) (e P) h := by
    intro a' ha'
    obtain ⟨a,ha,rfl⟩ := (full κ a').mp ha'
    obtain_dep ⟨i,hi,ai,x,hx,lift⟩ := tail a ha
    exact ⟨e i,mem.mpr hi,mem.mpr ai,e x,mem.mpr hx,(act i hi x hx).mpr lift⟩
  exact pass Ω gen gb e chk full inj Q₀ vq (e L) H₀ ok h co (e d) (mem.mpr hd) (e k) (mem.mpr hk)
    (responds Z ext block gen e chk full vq ez inj sub nf vf act)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
