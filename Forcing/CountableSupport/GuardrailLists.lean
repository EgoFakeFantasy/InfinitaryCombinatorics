import GuardrailTint
import GuardrailCluster
import GuardrailStamps

/-! Precompute the sequences following each guardrail and their coordinate tables. -/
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
open FilterZF
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Following_d / following_m (w T Q h y) in M using I₀ :=
  ⟪(∃ R, finite_sat_l(w,R) ∧ Drifts_d(w,T,R,y)) ∧
    ∀ k ∈ w, ∀ p, entry_sat_l(k,p,y) → Fits_d(T,Q,p,h)⟫

set_predicate Catalog_d / catalog_m (w E T Q h X) in M using I₀ :=
  ⟪∀ y, y ∈ X ↔ Formula.satisfies_isFunctionFromTo_iff(y,w,E) ∧ Following_d(w,T,Q,h,y)⟫
end

theoremₛ catalog (w E T Q h : M.Domain) : ∃ X, Catalog_d pairs w E T Q h X := by
  obtainₛ F,space := ⟪w ⟶ E⟫ using pairs
  obtainₛ X,cut := ⟪y ∈ F | Following_d(w,T,Q,h,y)⟫ using pairs
  exact ⟨X,fun y => (cut y).trans (and_congr (space y) Iff.rfl)⟩

section
variable (M : Structure.{u})

set_predicate Label_d / label_m (b y i k z) in M :=
  ⟪∃ p s, entry_sat_l(k,p,y) ∧ entry_sat_l(i,s,p) ∧ check_sat_l(b,z,s)⟫

set_predicate Sheet_d / sheet_m (w b P X i S) in M :=
  ⟪∀ a z, entry_sat_l(a,z,S) ↔ z ∈ P ∧ ∃ y ∈ X, ∃ k ∈ w,
    kpair_sat_l(a,y,k) ∧ Label_d(b,y,i,k,z)⟫

set_predicate Sheets_d / sheets_m (w b P δ X J) in M :=
  ⟪∀ i ∈ δ, ∃ S, Section_d(J,i,S) ∧ Sheet_d(w,b,P,X,i,S)⟫
end

include Z in
/-- All possible trial tables are available before the iteration
begins. They do not depend on which rows will actually be conditions. -/
theoremₛ sheets (w b P δ X : M.Domain) : ∃ J, Sheets_d M w b P δ X J := by
  obtainₛ I,dom := ⟪X × w⟫ using pairs
  obtainₛ B,box := ⟪I × P⟫ using pairs
  obtainₛ D,_ran,J,fn,law := ⟪i ∈ δ ↦ S | ∀ v, v ∈ S ↔ v ∈ B ∧
    ∃ a z, kpair_sat_l(v,a,z) ∧ ∃ y ∈ X, ∃ k ∈ w, kpair_sat_l(a,y,k) ∧ Label_d(b,y,i,k,z)⟫ using pairs
  case total =>
    intro i _
    obtainₛ S,cut := ⟪v ∈ B | ∃ a z, kpair_sat_l(v,a,z) ∧
      ∃ y ∈ X, ∃ k ∈ w, kpair_sat_l(a,y,k) ∧ Label_d(b,y,i,k,z)⟫
    exact ⟨S,cut⟩
  case unique => exact fun _ _ U V h g => Z.1.eq_of_same_members U V fun v => (h v).trans (g v).symm
  refine ⟨J,fun i hi => ?_⟩
  obtain_dep ⟨S,_,is'⟩ := fn.2.2 i hi
  have row := ((law i S).mp is').2
  refine ⟨S,fun a z => ⟨?_,fun h => ⟨S,is',h⟩⟩,fun a z => ?_⟩
  · rintro ⟨U,iu,az⟩
    exact fn.1.2 _ _ _ iu is' ▸ az
  constructor
  · rintro ⟨v,key,hv⟩
    obtain_dep ⟨vb,c,u,tag,some⟩ := (row v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    obtain_dep ⟨_,_,_,hz,h⟩ := (box v).mp vb
    exact ⟨(kpair_injective_l M h key).2 ▸ hz,some⟩
  rintro ⟨hz,y,hy,k,hk,tag,read⟩
  obtain_dep ⟨v,key⟩ := (pairs).total a z
  exact ⟨v,key,(row v).mpr ⟨(box v).mpr ⟨a,(dom a).mpr ⟨y,hy,k,hk,tag⟩,z,hz,key⟩,
    a,z,key,y,hy,k,hk,tag,read⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
