import NiceSupport

/-! Both inclusions between the trace of the big name stock and the small forcing's names. -/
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
/-- For each retained condition include its whole column of
possible pairs. This costs at most ν outputs, independent of |D|. -/
theoremₛ columns (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (hb : M.mem b D) (size : card N ν) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B, Trace_d M D H B → ∀ t, Simple_d M b B N t → M.MemberSubset t H := by
  obtain_dep ⟨C,hc,_⟩ := check_image_l zf hb N
  obtain_dep ⟨g,hg⟩ := Matrix.checks_small Z hc
  obtain_dep ⟨f,hf⟩ := size
  have small := ZF.exists_compositionInjection zf pairs hg hf
  obtainₛ Y,prod := ⟪C × D⟫ using pairs
  obtainₛ W,un := ⟪D ∪ Y⟫
  obtainₛ R,_rel,law := ⟪p, u ∈ W | ∃ s ∈ C, kpair_sat_l(u,s,p)⟫ using pairs
  have bound p (_ : M.mem p D) : ∃ A, card A ν ∧
      ∀ u, M.mem u Y → ent p u R → M.mem u A := by
    obtain_dep ⟨P,one,sm⟩ := singleton_small Z hw inf p
    obtainₛ A,pr := ⟪C × P⟫ using pairs
    refine ⟨A,ZF.infinite_product_l pairs zf hw inf small sm pr,fun u _ pu => ?_⟩
    obtain_dep ⟨_,_,s,hs,key⟩ := (law p u).mp pu
    exact (pr u).mpr ⟨s,hs,p,(one p).mpr rfl,key⟩
  obtain_dep ⟨F,r,ok⟩ := points Z hw inf D Y R bound
  refine ⟨F,r,fun H stable B tr t sim u hu => ?_⟩
  obtain_dep ⟨s,p,hp,key,c⟩ := sim u hu
  obtain ⟨pd,ph⟩ := (tr p).mp hp
  have hs := (hc s).mpr c
  have uy := (prod u).mpr ⟨s,hs,p,pd,key⟩
  exact ok H stable p pd ph u uy
    ((law p u).mpr ⟨(un p).mpr (.inl pd),(un u).mpr (.inr uy),s,hs,key⟩)

/-- Exact intersection of the two name stocks. This is needed
in both directions, for the arbitrary argument and for the rows
of a prescribed family, respectively. -/
theoremₛ pool_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (hb : M.mem b D) (size : card N ν) (stock : Pool_d pairs ν b D N P) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B, Trace_d M D H B → ∀ t, Nice_d pairs ν b B N t ↔ M.mem t P ∧ M.mem t H := by
  obtain_dep ⟨F,a,left⟩ := columns Z hw inf hb size
  obtain_dep ⟨G,c,close⟩ := collect Z hw inf P
  obtain_dep ⟨K,d,right⟩ := support_rule Z hw inf stock
  obtain_dep ⟨J,j,u⟩ := combine Z hw inf a c
  obtain_dep ⟨L,l,v⟩ := combine Z hw inf j d
  refine ⟨L,l,fun H stable B tr t => ?_⟩
  obtain ⟨m,n⟩ := (v H).mp stable
  obtain ⟨p,q⟩ := (u H).mp m
  constructor
  · intro h
    have tp := (stock t).mpr (enlarge Z (fun x hx => ((tr x).mp hx).1) h)
    exact ⟨tp,close H q t tp h.2 (left H p B tr t h.1)⟩
  exact fun h => right H n B tr t h.1 h.2

end Submatrix
end InfinitaryCombinatorics.CountableSupport
