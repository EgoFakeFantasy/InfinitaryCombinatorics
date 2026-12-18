import GuardrailTruth
import RectangleSlot

/-! Tests of the variable order on a fixed alphabet of labels. -/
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
variable (M : Structure.{u}) in
/-- The comparison of two checked labels is evaluated in the
prefix. The order W is an arbitrary name. -/
set_predicate Press_d / press_m (D V b W r x z) in M :=
  ⟪∃ s u, check_sat_l(b,x,s) ∧ check_sat_l(b,z,u) ∧ rel_force_sat_l(D,V,D,W,r,s,u)⟫

variable (O : order D V D)
include Z O

theoremₛ press_down (hb : M.mem b D) (nw : Name_d M D W)
    (hr : M.mem r D) (hp : M.mem p D) (pr : ent p r V)
    (h : Press_d M D V b W r x z) : Press_d M D V b W p x z := by
  obtain_dep ⟨s,u,cs,cu,e⟩ := h
  have name {x v} (c : Check_d M b x v) := check_name_l M (check_range_l M zf) hb c
  exact ⟨s,u,cs,cu,(rel_force_regular_l O zf nw (name cs) (name cu)).1 r p hr
    ⟨hp,nz Z hp,pr⟩ e⟩

theoremₛ press_iff (hb : M.mem b D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    {Q₀ : (large).Domain} (vq : Qval_d M D V D Ω W Q₀) :
    Entry_d (large) (e x) (e z) Q₀ ↔ ∃ r, Ω r ∧ Press_d M D V b W r x z := by
  constructor
  · intro edge
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb x
    obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf hb z
    obtain_dep ⟨p,gp,h⟩ := (rel_force_truth_l O zf gen (chk x s cs) (chk z u cu) vq).mpr edge
    exact ⟨p,gp,s,u,cs,cu,h⟩
  rintro ⟨p,gp,s,u,cs,cu,h⟩
  exact (rel_force_truth_l O zf gen (chk x s cs) (chk z u cu) vq).mp ⟨p,gp,h⟩

omit O in
theoremₛ slot_iff (row : Row_stage_d M i D V b) (ca : Check_d M b P B)
    (next : Row_next_d M i D V b B W t C J)
    (hr : M.mem r D) (ha : M.mem a D) (hp : M.mem p P) (hq : M.mem q P)
    (left : Matrix.Slot_d M i b t r p x) (right : Matrix.Slot_d M i b t a q y) :
    ent x y J ↔ ent r a V ∧ Press_d M D V b W r p q :=
  slot_rel Z row ca next hr ha hp hq left right

end Guardrail
end InfinitaryCombinatorics.CountableSupport
