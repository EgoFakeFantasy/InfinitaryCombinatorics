import HullPieces

/-! Intersecting an old cover with all rows of the new chain. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
/-- Intersect each old piece with each row. The number of pieces
is bounded by the product of the old number and the new length. -/
theoremₛ rectangles (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ρ)
    (len : card δ ρ) (size : card Y ρ) (sq : M.IsSequenceOfLength pairs f δ)
    (sub : ∀ U, M.mem U Y → M.MemberSubset U S) :
    ∃ W, card W ρ ∧ ∀ B, M.mem B W ↔
      ∃ U, M.mem U Y ∧ ∃ i K, ent i K f ∧ Trace_d M U K B := by
  obtainₛ P,prod := ⟪Y × δ⟫ using pairs
  obtainₛ T,pow := ⟪𝒫(S)⟫
  obtainₛ g,fn,law := ⟪z ∈ P ↦ B ∈ T | ∃ U i K,
    kpair_sat_l(z,U,i) ∧ entry_sat_l(i,K,f) ∧ Trace_d(U,K,B)⟫ using pairs
  case total =>
    intro z hz
    obtain_dep ⟨U,_,i,hi,key⟩ := (prod z).mp hz
    obtain_dep ⟨K,ik⟩ := (sq.2.2 i).mp hi
    obtain_dep ⟨B,tr⟩ := trace Z U K
    exact ⟨B,U,i,K,key,ik,tr⟩
  case unique =>
    rintro z hz B C ⟨U,i,K,key,ik,h⟩ ⟨V,j,L,tag,jl,t⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    have eq := sq.2.1.2 _ K L ik jl
    subst L
    exact trace_unique Z h t
  case bound =>
    rintro z B hz ⟨U,i,K,key,_,tr⟩
    obtain_dep ⟨V,hv,j,_,tag⟩ := (prod z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact (pow B).mpr (fun x hx => sub _ hv x ((tr x).mp hx).1)
  obtainₛ W,ran := ⟪ranₛ(g)⟫
  have smallP := ZF.infinite_product_l pairs zf hw inf size len prod
  refine ⟨W,small_range Z inf.1.1 smallP fn.1 fn.2.1 ran,fun B => (ran B).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,zb⟩
    obtain_dep ⟨hz,U,i,K,key,ik,tr⟩ := (law z B).mp zb
    obtain_dep ⟨V,hv,j,_,tag⟩ := (prod z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact ⟨_,hv,_,K,ik,tr⟩
  rintro ⟨U,hu,i,K,ik,tr⟩
  obtain_dep ⟨z,key⟩ := (pairs).total U i
  exact ⟨z,(law z B).mpr ⟨(prod z).mpr ⟨U,hu,i,(sq.2.2 i).mpr ⟨K,ik⟩,key⟩,
    U,i,K,key,ik,tr⟩⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
