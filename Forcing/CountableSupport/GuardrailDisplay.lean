import GuardrailExact

/-! Density of the exact pure rows and the root requirements. -/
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
theoremₛ Extension.display (ext : Extension pairs i j b t P D V B R W) (hw : M.IsOmega w)
    (prev : Display_d pairs w b t P D V) : Display_d pairs w b t P B R := by
  intro x hx
  obtain_dep ⟨_,ca,named,next⟩ := ext.factor
  obtain_dep ⟨r,p,y,hr,hp,hy,tag,yx⟩ := slot_dense Z ext.row ca next named hx
  obtain_dep ⟨a,ha,ar,pure',exact'⟩ := prev r hr
  obtain_dep ⟨q,hq,tag'⟩ := slot Z ext.row ca next ha hp
  have rr := ((ext.edge Z hr hr hp hp tag tag).mp (ext.ran.order.refl y hy)).2
  have qy := (ext.edge Z ha hr hp hp tag' tag).mpr
    ⟨ar,press_down Z ext.row.order ext.row.base named.2.1 hr ha ar rr⟩
  exact ⟨q,hq,ext.ran.order.trans q y x hq hy hx qy yx,
    pure_append Z hw pure' hp tag',ext.exact_slot Z ha exact' hp tag'⟩

theoremₛ display_limit (hw : M.IsOmega w)
    (sys : Row_system_d pairs δ F G b) (fs : Row_system_supp_d pairs false w F)
    (lim : M.IsLimitOrdinal α) (hd : ent α D F) (hv : ent α V G)
    (ih : ∀ i, M.mem i α → ∀ B R, ent i B F → ent i R G → Display_d pairs w b t P B R) :
    Display_d pairs w b t P D V := by
  intro x hx
  obtain_dep ⟨i,B,R,hi,hb,hr,xb⟩ := earlier Z hw sys fs lim hd hv hx
  obtain_dep ⟨p,hp,px,pure',ex⟩ := ih i hi B R hb hr x xb
  have link := sys.links i α B R D V hb hr hd hv (lim.1.transitive.memberSubset hi)
  refine ⟨p,link.mem p hp,(link.order _ _ hp xb).mpr px,pure',?_⟩
  intro q hq all
  obtain_dep ⟨r,hr,rest⟩ := link.restrict q hq
  have rp := exact_before Z link ex hq rest all
  exact (sys.stages _ _ _ hd hv).order.trans _ _ _ hq (link.mem _ hr) (link.mem _ hp)
    (link.below q r hq rest) ((link.order _ _ hr hp).mpr rp)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Rooted_d / rooted_m (w δ X K P) in M using I₀ :=
  ⟪∀ y ∈ X, (∃ H, finite_sat_l(w,H) ∧ ∀ i ∈ δ, ∀ z ∈ P, Letter_d(K,i,y,z) → i ∈ H) ∧
    ∀ i ∈ δ, ∀ z ∈ P, ∀ u ∈ P, Letter_d(K,i,y,z) → Letter_d(K,i,y,u) →
      Formula.satisfies_extensionalEq_iff_eq(z,u)⟫

variable (M : Structure.{u}) in
set_predicate Starts_d / starts_m (i b t P D V X K) in M :=
  ⟪∀ y ∈ X, ∃ p ∈ D, Covers_d(i,b,t,P,D,V,K,y,p)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Prepared_d / prepared_m (w b t P X K F G i) in M using I₀ :=
  ⟪∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
    Display_d(w,b,t,P,D,V) ∧ Starts_d(i,b,t,P,D,V,X,K)⟫

end Guardrail
end InfinitaryCombinatorics.CountableSupport
