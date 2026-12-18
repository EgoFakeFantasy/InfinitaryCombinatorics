import GuardrailPrepared

/-! Fix the domain and colors of possible checked conditions before running the iteration. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- A fixed pool of possible checked rows, chosen before the
iterands. It need not know their order or top. -/
set_predicate Rows_d / rows_m (w b P δ E) in M using I₀ :=
  ⟪∀ p, p ∈ E ↔ row_sat_l(δ,p) ∧ Pure_d(w,b,P,p)⟫

theoremₛ pool (w b P δ : M.Domain) : ∃ E, Rows_d pairs w b P δ E := by
  obtainₛ B,one := ⟪{b}⟫
  obtain_dep ⟨S,law,_⟩ := check_image_l zf ((one b).mpr rfl) P
  obtainₛ W,prod' := ⟪δ × S⟫ using pairs
  obtainₛ T,pow := ⟪𝒫(W)⟫
  obtainₛ E,cut := ⟪p ∈ T | row_sat_l(δ,p) ∧ Pure_d(w,b,P,p)⟫ using pairs
  refine ⟨E,fun p => (cut p).trans ⟨And.right,fun h => ⟨(pow p).mpr ?_,h⟩⟩⟩
  intro v hv
  obtain_dep ⟨i,s,tag,z,hz,cs⟩ := h.2.2 v hv
  exact (prod' v).mpr ⟨i,h.1.domain i s ⟨v,tag,hv⟩,s,(law s).mpr ⟨z,hz,cs⟩,tag⟩

section
variable (M : Structure.{u})
set_predicate Palette_d / palette_m (δ P Y C) in M :=
  ⟪∀ i ∈ δ, ∀ z ∈ P, ∃ c ∈ Y, Allows_d(C,i,z,c)⟫

set_predicate Hue_d / hue_m (b P C p i c) in M :=
  ⟪∃ z ∈ P, Allows_d(C,i,z,c) ∧ ∃ s, check_sat_l(b,z,s) ∧ entry_sat_l(i,s,p)⟫

set_predicate Tint_d / tint_m (b P E Y C T Q) in M :=
  ⟪(∀ p ∈ E, ∀ i, entry_sat_l(p,i,T) ↔ ∃ s, entry_sat_l(i,s,p)) ∧
    ∀ p ∈ E, ∀ i c, Allows_d(Q,p,i,c) ↔ c ∈ Y ∧ Hue_d(b,P,C,p,i,c)⟫
end

include Z in
theoremₛ label (pure' : Pure_d pairs w b P p) (edge : ent i s p) :
    ∃ z, M.mem z P ∧ Check_d M b z s := by
  obtain_dep ⟨u,tag,hu⟩ := edge
  obtain_dep ⟨j,t,key,z,hz,ct⟩ := pure'.2 u hu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
  exact ⟨z,hz,ct⟩

theoremₛ colored (rows : Rows_d pairs w b P δ E)
    (palette : Palette_d M δ P Y C) (paint : Tint_d M b P E Y C T Q) :
    Colored_d M δ Y E T Q := by
  intro p hp i pi
  obtain ⟨row,pure'⟩ := (rows p).mp hp
  obtain_dep ⟨s,is'⟩ := (paint.1 p hp i).mp pi
  have hi := row.domain i s is'
  obtain_dep ⟨z,hz,cs⟩ := label Z pure' is'
  obtain_dep ⟨c,hc,ok⟩ := palette i hi z hz
  exact ⟨hi,c,hc,(paint.2 p hp i c).mpr ⟨hc,z,hz,ok,s,cs,is'⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
