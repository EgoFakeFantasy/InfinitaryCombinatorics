import SubmatrixPoints
import NiceNames

/-! Recover the actual coefficient support of every small name in a trace. -/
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
/-- Support is small even when several checked names use
the same condition. Count the projection of the set of pairs. -/
theoremₛ support (o : ord ν) (h : Nice_d pairs ν b D N t) :
    ∃ A, card A ν ∧ ∀ s p, ent s p t → M.mem p A := by
  obtainₛ f,fn,law := ⟪u ∈ t ↦ p ∈ D | ∃ s, kpair_sat_l(u,s,p)⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨s,p,_,key,_⟩ := h.1 u hu
    exact ⟨p,s,key⟩
  case unique =>
    rintro u _ p q ⟨s,a⟩ ⟨v,b⟩
    exact (kpair_injective_l M a b).2
  case bound =>
    rintro u p hu ⟨s,key⟩
    exact (simple_entry h.1 (s := s) (p := p) ⟨u,key,hu⟩).1
  obtainₛ A,ran := ⟪ranₛ(f)⟫
  refine ⟨A,small_range Z o h.2 fn.1 fn.2.1 ran,?_⟩
  rintro s p ⟨u,key,hu⟩
  exact (ran p).mpr ⟨u,(law u p).mpr ⟨hu,s,key⟩⟩

theoremₛ support_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (stock : Pool_d pairs ν b D N P) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B, Trace_d M D H B → ∀ t, M.mem t P → M.mem t H → Nice_d pairs ν b B N t := by
  obtainₛ W,un := ⟪P ∪ D⟫
  obtainₛ R,_rel,law := ⟪t, p ∈ W | ∃ s, entry_sat_l(s,p,t)⟫ using pairs
  have bound t (ht : M.mem t P) : ∃ A, card A ν ∧
      ∀ p, M.mem p D → ent t p R → M.mem p A := by
    obtain_dep ⟨A,sm,ok⟩ := support Z inf.1.1 ((stock t).mp ht)
    refine ⟨A,sm,fun p _ h => ?_⟩
    obtain_dep ⟨_,_,s,sp⟩ := (law t p).mp h
    exact ok s p sp
  obtain_dep ⟨F,r,close⟩ := points Z hw inf P D R bound
  refine ⟨F,r,fun H stable B tr t ht th => ?_⟩
  obtain ⟨s,small⟩ := (stock t).mp ht
  refine ⟨fun u hu => ?_,small⟩
  obtain_dep ⟨x,p,hp,key,c⟩ := s u hu
  have ph := close H stable t ht th p hp
    ((law t p).mpr ⟨(un t).mpr (.inl ht),(un p).mpr (.inr hp),x,u,key,hu⟩)
  exact ⟨x,p,(tr p).mpr ⟨hp,ph⟩,key,c⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
