import GuardrailDelta

/-! Count the allowed assignments on the root by finite graphs. -/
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
section
variable (M : Structure.{u})

/-- Multiple legal colors may be available for the same coordinate. -/
set_predicate Allows_d / allows_m (Q i x y) in M :=
  ⟪∃ v, kpair_sat_l(v,i,x) ∧ entry_sat_l(v,y,Q)⟫

set_predicate Colored_d / colored_m (I X A T Q) in M :=
  ⟪∀ i ∈ A, ∀ x, entry_sat_l(i,x,T) → x ∈ I ∧ ∃ y ∈ X, Allows_d(Q,i,x,y)⟫

set_predicate Fits_d / fits_m (T Q i h) in M :=
  ⟪∀ x, entry_sat_l(i,x,T) → ∃ y, entry_sat_l(x,y,h) ∧ Allows_d(Q,i,x,y)⟫

set_predicate OnRoot_d / onRoot_m (R Q i f) in M :=
  ⟪∀ x ∈ R, ∃ y, entry_sat_l(x,y,f) ∧ Allows_d(Q,i,x,y)⟫
end

theoremₛ finite_graph (hw : M.IsOmega w) (fr : fin w R) (fn : func f R X) : fin w f := by
  obtainₛ U,_r,g,fg,law := ⟪x ∈ R ↦ v | ∃ y, entry_sat_l(x,y,f) ∧ kpair_sat_l(v,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
    obtain_dep ⟨v,p⟩ := (pairs).total x y
    exact ⟨v,y,xy,p⟩
  case unique =>
    rintro x _ v u ⟨y,xy,tag⟩ ⟨z,xz,key⟩
    have eq := fn.1.2 x y z xy xz
    subst z
    exact kpair_unique_l M Z.1 tag key
  have ff : func g R f := by
    refine ⟨fg.1,fg.2.1,fun x hx => ?_⟩
    obtain_dep ⟨v,_,xv⟩ := fg.2.2 x hx
    obtain_dep ⟨_,y,⟨u,key,hu⟩,tag⟩ := (law x v).mp xv
    exact ⟨v,(kpair_unique_l M Z.1 key tag) ▸ hu,xv⟩
  apply ZF.finite_image_l pairs zf hw fr ff
  intro v hv
  obtain_dep ⟨x,y,key⟩ := fn.1.1 v hv
  have hx := fn.input_mem_of_pairMember (show ent x y f from ⟨v,key,hv⟩)
  exact ⟨x,hx,(law x v).mpr ⟨hx,y,⟨v,key,hv⟩,key⟩⟩

theoremₛ root_palette (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (fr : fin w R) (sx : card X μ) (space : M.IsFunctionSpace pairs F R X) :
    card F μ := by
  obtain_dep ⟨n,hn,sz⟩ := fr
  obtainₛ P,rect := ⟪R × X⟫ using pairs
  have sm := compose_size Z sz (subset_size Z ((hw.isOrdinal kp).transitive.memberSubset hn) inf.2)
  obtain_dep ⟨Y,py,smallY⟩ := ZF.finite_family_space_l pairs zf hw inf
    (ZF.infinite_product_l pairs zf hw inf sm sx rect)
  refine subset_size Z ?_ smallY
  intro f hf
  have fn := (space f).mp hf
  refine (py f).mpr ⟨?_,finite_graph Z hw ⟨n,hn,sz⟩ fn⟩
  intro v hv
  obtain_dep ⟨x,y,tag⟩ := fn.1.1 v hv
  have xy : ent x y f := ⟨v,tag,hv⟩
  exact (rect v).mpr ⟨x,fn.input_mem_of_pairMember xy,y,fn.output_mem_of_pairMember xy,tag⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
