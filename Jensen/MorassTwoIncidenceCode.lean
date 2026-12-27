import MorassTwoSharedPaths

/-! # Encoding proper incidence data by a subset of κ

The same injection of triples is used for both coordinate triples
and the triple consisting of a tag and the two indices. Thus a code
is a subset of κ even if an upper map has a very large set as its
representation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate Slot_d / morassTwoSlot_m (J k g i a u j b v) in M :=
  ⟪∃ p q, MarkKey_d(J,p,i,a,u) ∧ MarkKey_d(J,q,j,b,v) ∧ MarkKey_d(J,k,g,p,q)⟫

set_predicate Fact_d / morassTwoFact_m (D U V r s t g i a u j b v) in M :=
  ⟪(Same_d(g,r) ∧ Rect_d(V,i,a,u,j,b,v)) ∨ (Same_d(g,s) ∧ Edge_d(D,i,a,j,b)) ∨
    (Same_d(g,t) ∧ LaterMark_d(U,i,a,u,j,b,v))⟫

set_predicate IncidenceBit_d / morassTwoIncidenceBit_m (J r s t D U V k) in M :=
  ⟪∃ g i a u j b v, Slot_d(J,k,g,i,a,u,j,b,v) ∧ Fact_d(D,U,V,r,s,t,g,i,a,u,j,b,v)⟫

set_predicate IncidenceCode_d / morassTwoIncidenceCode_m (κ J r s t D U V C) in M :=
  ⟪∀ k, k ∈ C ↔ k ∈ κ ∧ IncidenceBit_d(J,r,s,t,D,U,V,k)⟫

theoremₛ incidence_code (Z : M.Models ZF) (κ J r s t D U V : M.Domain) :
    ∃ C, IncidenceCode_d κ J r s t D U V C := by
  obtainₛ C, read := ⟪k ∈ κ | IncidenceBit_d(J,r,s,t,D,U,V,k)⟫
  exact ⟨C,read⟩

structure Tags (Z : M.Models ZF) (κ J r s t : M.Domain) : Prop extends MarkIndex Z κ J where
  first : M.mem r κ
  second : M.mem s κ
  third : M.mem t κ
  rs : r ≠ s
  rt : r ≠ t
  st : s ≠ t

theoremₛ tags (base : Base Z ω κ) : ∃ J r s t, Tags Z κ J r s t := by
  obtain ⟨J,h⟩ := mark_index base
  obtain ⟨r,rk⟩ := base.lim.2.1
  obtain ⟨s,sk,rs⟩ := base.lim.2.2 _ rk
  obtain ⟨t,tk,st⟩ := base.lim.2.2 _ sk
  have rt := (base.ord.mem tk).transitive _ st _ rs
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  exact ⟨J,r,s,t,h,rk,sk,tk,fun e => ir _ (e ▸ rs),fun e => ir _ (e ▸ rt),fun e => ir _ (e ▸ st)⟩

namespace Tags
variable (idx : Tags Z κ J r s t)
include idx

theoremₛ slot (gk : M.mem g κ) (ik : M.mem i κ) (ak : M.mem a κ) (uk : M.mem u κ)
    (jk : M.mem j κ) (bk : M.mem b κ) (vk : M.mem v κ) :
    ∃ k, M.mem k κ ∧ Slot_d J k g i a u j b v := by
  obtain ⟨p,pk,l⟩ := idx.key ik ak uk
  obtain ⟨q,qk,m⟩ := idx.key jk bk vk
  obtain ⟨k,kk,n⟩ := idx.key gk pk qk
  exact ⟨k,kk,p,q,l,m,n⟩

theoremₛ decode (code : IncidenceCode_d κ J r s t D U V C)
    (kk : M.mem k κ) (q : Slot_d J k g i a u j b v) :
    M.mem k C ↔ Fact_d D U V r s t g i a u j b v := by
  refine ⟨?_,fun h => (code _).mpr ⟨kk,g,i,a,u,j,b,v,q,h⟩⟩
  intro m
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,l',n',w'⟩,h⟩ := (code _).mp m
  obtain ⟨_,_,l,n,w⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := idx.one w' w
  obtain ⟨rfl,rfl,rfl⟩ := idx.one l' l
  obtain ⟨rfl,rfl,rfl⟩ := idx.one n' n
  exact h

theoremₛ fact (code : IncidenceCode_d κ J r s t D U V C)
    (other : IncidenceCode_d κ J r s t D' U' V' C)
    (gk : M.mem g κ) (ik : M.mem i κ) (ak : M.mem a κ) (uk : M.mem u κ)
    (jk : M.mem j κ) (bk : M.mem b κ) (vk : M.mem v κ) :
    Fact_d D U V r s t g i a u j b v → Fact_d D' U' V' r s t g i a u j b v := by
  obtain ⟨_,m,l⟩ := idx.slot gk ik ak uk jk bk vk
  exact fun h => (idx.decode other m l).mp ((idx.decode code m l).mpr h)

end Tags

end InfinitaryCombinatorics.Jensen.MorassTwo
