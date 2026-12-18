import GuardrailDichotomy

/-! Using a ground limit selector to record all root assignments ahead of the iteration. -/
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
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Response_d / response_m (w b P W h X i R) in M using I₀ :=
  ⟪∀ y z, entry_sat_l(y,z,R) ↔ y ∈ X ∧ z ∈ P ∧ ∃ f,
    Line_d(w,P,b,y,i,f) ∧ Bounding.mark_sat_l(W,h,f,z)⟫

set_predicate Answers_d / answers_m (w b P W h X δ K) in M using I₀ :=
  ⟪∀ i ∈ δ, ∃ R, Section_d(K,i,R) ∧ Response_d(w,b,P,W,h,X,i,R)⟫
end

theoremₛ answers (w b P W h X δ : M.Domain) : ∃ K, Answers_d pairs w b P W h X δ K := by
  obtainₛ B,box := ⟪X × P⟫ using pairs
  obtainₛ D,_ran,K,fn,law := ⟪i ∈ δ ↦ R | ∀ v, v ∈ R ↔ v ∈ B ∧
    ∃ y z, kpair_sat_l(v,y,z) ∧ ∃ f, Line_d(w,P,b,y,i,f) ∧ Bounding.mark_sat_l(W,h,f,z)⟫ using pairs
  case total =>
    intro i _
    obtainₛ R,cut := ⟪v ∈ B | ∃ y z, kpair_sat_l(v,y,z) ∧
      ∃ f, Line_d(w,P,b,y,i,f) ∧ Bounding.mark_sat_l(W,h,f,z)⟫ using pairs
    exact ⟨R,cut⟩
  case unique => exact fun _ _ U V h g => Z.1.eq_of_same_members U V fun v => (h v).trans (g v).symm
  refine ⟨K,fun i hi => ?_⟩
  obtain_dep ⟨R,_,ir⟩ := fn.2.2 i hi
  have row := ((law i R).mp ir).2
  refine ⟨R,fun a z => ⟨?_,fun h => ⟨R,ir,h⟩⟩,fun y z => ?_⟩
  · rintro ⟨U,iu,az⟩
    exact fn.1.2 _ _ _ iu ir ▸ az
  constructor
  · rintro ⟨v,key,hv⟩
    obtain_dep ⟨vb,c,u,tag,some⟩ := (row v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    obtain_dep ⟨_,hy,_,hz,h⟩ := (box v).mp vb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h key
    exact ⟨hy,hz,some⟩
  rintro ⟨hy,hz,some⟩
  obtain_dep ⟨v,key⟩ := (pairs).total y z
  exact ⟨v,key,(row v).mpr ⟨(box v).mpr ⟨y,hy,z,hz,key⟩,y,z,key,some⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
