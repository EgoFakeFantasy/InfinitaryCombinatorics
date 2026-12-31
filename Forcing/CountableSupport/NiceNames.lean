import SuborderComplete
import ConePreservation
import ConeChoice

/-! A set of small names for subsets of a ground set, internal to arbitrary models. -/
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
section
variable (M : Structure.{u})

/-- A subset name uses only checked elements of the given set.
The carrier of the name is the set of pairs, not its domain. -/
set_predicate Simple_d / simple_m (b D N t) in M :=
  ⟪∀ u ∈ t, ∃ s, ∃ p ∈ D, kpair_sat_l(u,s,p) ∧ ∃ i ∈ N, check_sat_l(b,i,s)⟫

set_predicate Checks_d / checks_m (b N C) in M :=
  ⟪∀ s, s ∈ C ↔ ∃ i ∈ N, check_sat_l(b,i,s)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Nice_d / nice_m (ν b D N t) in M using I :=
  ⟪Simple_d(b,D,N,t) ∧ Formula.satisfies_cardinalLessOrEqual_iff(t,ν)⟫

set_predicate Pool_d / pool_m (ν b D N P) in M using I :=
  ⟪∀ t, t ∈ P ↔ Nice_d(ν,b,D,N,t)⟫
end

include Z in
theoremₛ simple_name (hb : M.mem b D) (s : Simple_d M b D N t) : Name_d M D t := by
  apply (name_unfold_l M (name_ops_l M zf) D t).mpr
  intro u hu
  obtain_dep ⟨a,p,hp,tag,_,_,c⟩ := s u hu
  exact ⟨a,p,tag,hp,check_name_l M (check_range_l M zf) hb c⟩

theoremₛ simple_entry (h : Simple_d M b D N t) (sp : ent s p t) :
    M.mem p D ∧ ∃ i, M.mem i N ∧ Check_d M b i s := by
  obtain_dep ⟨u,tag,hu⟩ := sp
  obtain_dep ⟨a,q,hq,k,c⟩ := h u hu
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k tag
  exact ⟨hq,c⟩

theoremₛ simple_product (h : Simple_d M b D N t) (c : Checks_d M b N C)
    (prod : M.IsCartesianProduct pairs W C D) : M.MemberSubset t W := by
  intro u hu
  obtain_dep ⟨s,p,hp,tag,x⟩ := h u hu
  exact (prod u).mpr ⟨s,(c s).mpr x,p,hp,tag⟩

theoremₛ pool (hb : M.mem b D) (ν N : M.Domain) : ∃ P, Pool_d pairs ν b D N P := by
  obtain_dep ⟨C,c,_⟩ := check_image_l zf hb N
  obtainₛ W,prod := ⟪C × D⟫ using pairs
  obtainₛ Y,py := ⟪𝒫(W)⟫
  obtainₛ P,cut := ⟪t ∈ Y | Nice_d(ν,b,D,N,t)⟫ using pairs
  exact ⟨P,fun t => (cut t).trans ⟨And.right,fun h =>
    ⟨(py t).mpr (simple_product Z h.1 c prod),h⟩⟩⟩

/-- Enlarge the ambient poset by inclusion without changing the
name or any of its coefficients. -/
theoremₛ enlarge (sub : M.MemberSubset B D) (h : Nice_d pairs ν b B N t) :
    Nice_d pairs ν b D N t := by
  refine ⟨fun u hu => ?_,h.2⟩
  obtain_dep ⟨s,p,hp,key⟩ := h.1 u hu
  exact ⟨s,p,sub p hp,key⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
