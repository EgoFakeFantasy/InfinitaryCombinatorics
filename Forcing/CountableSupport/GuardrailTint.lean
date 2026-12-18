import GuardrailPool

/-! Pull the prescribed colors back to the space of possible finite conditions. -/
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
theoremₛ tint (rows : Rows_d pairs w b P δ E) (Y C : M.Domain) :
    ∃ T Q, Tint_d M b P E Y C T Q := by
  obtainₛ W,un := ⟪E ∪ δ⟫
  obtainₛ U,box := ⟪E × δ⟫ using pairs
  obtainₛ L,more := ⟪U ∪ Y⟫
  obtainₛ T,_rel,supp := ⟪p, i ∈ W | ∃ s, entry_sat_l(i,s,p)⟫ using pairs
  obtainₛ Q,_rel',law := ⟪v, c ∈ L | c ∈ Y ∧ ∃ p i, kpair_sat_l(v,p,i) ∧ Hue_d(b,P,C,p,i,c)⟫ using pairs
  refine ⟨T,Q,?_,?_⟩
  · intro p hp i
    refine (supp p i).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨s,is'⟩
    exact ⟨(un p).mpr (Or.inl hp),(un i).mpr (Or.inr (((rows p).mp hp).1.domain i s is')),s,is'⟩
  intro p hp i c
  constructor
  · rintro ⟨v,tag,vc⟩
    obtain_dep ⟨_,_,hc,q,j,key,hue⟩ := (law v c).mp vc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨hc,hue⟩
  rintro ⟨hc,hue⟩
  have hi : M.mem i δ := by
    obtain_dep ⟨_,_,_,s,_,is'⟩ := hue
    exact ((rows p).mp hp).1.domain i s is'
  obtain_dep ⟨v,key⟩ := (pairs).total p i
  exact ⟨v,key,(law v c).mpr ⟨(more v).mpr (Or.inl ((box v).mpr ⟨p,hp,i,hi,key⟩)),
    (more c).mpr (Or.inr hc),hc,p,i,key,hue⟩⟩

theoremₛ finite_rows (hw : M.IsOmega w) (rows : Rows_d pairs w b P δ E)
    (paint : Tint_d M b P E Y C T Q) : FiniteRows_d pairs w E T := by
  intro p hp
  obtain ⟨row,⟨n,hn,sz⟩,_⟩ := (rows p).mp hp
  obtainₛ U,_r,f,fn,law := ⟪v ∈ p ↦ i | ∃ s, kpair_sat_l(v,i,s)⟫ using pairs
  case total => exact row.graph
  case unique =>
    rintro v _ i j ⟨s,a⟩ ⟨u,h⟩
    exact (kpair_injective_l M a h).1
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  refine ⟨R,⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) sz fn.1 fn.2.1 ran⟩,fun i => ?_⟩
  rw [paint.1 p hp i]
  constructor
  · intro hi
    obtain_dep ⟨v,vi⟩ := (ran i).mp hi
    obtain_dep ⟨hv,s,tag⟩ := (law v i).mp vi
    exact ⟨s,v,tag,hv⟩
  rintro ⟨s,v,tag,hv⟩
  exact (ran i).mpr ⟨v,(law v i).mpr ⟨hv,s,tag⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
