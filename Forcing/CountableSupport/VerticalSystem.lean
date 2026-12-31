import VerticalEntry
import MatrixChain

/-! A directed vertical cover by schedules and the union of their conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

section
variable (M : Structure.{u})

/-- A nonempty directed family of schedules with union S. -/
set_predicate Cover_d / cover_m (S X Y) in M :=
  ⟪(∃ U, U ∈ Y) ∧ Y ⊆ X ∧ (∀ U ∈ Y, U ⊆ S) ∧
    (∀ U ∈ Y, ∀ V ∈ Y, ∃ W ∈ Y, U ⊆ W ∧ V ⊆ W) ∧
    ∀ z ∈ S, ∃ U ∈ Y, z ∈ U⟫

set_predicate Occurs_d / occurs_m (L i r U) in M :=
  ⟪∃ H K B R, Cell_d(L,U,H,K) ∧ entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧ r ∈ B⟫

set_predicate Down_d / down_m (Y L i r) in M :=
  ⟪∃ U ∈ Y, Occurs_d(L,i,r,U)⟫

set_predicate Direct_d / direct_m (Y L F G i) in M :=
  ⟪∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
    ∀ x ∈ D, ∃ r, Down_d(Y,L,i,r) ∧ entry_sat_l(r,x,V)⟫

set_predicate Active_d / active_m (δ b Y L) in M :=
  ⟪∀ U ∈ Y, ∀ H K, Cell_d(L,U,H,K) → Loaded_d(δ,b,U,H,K)⟫
end

theoremₛ cover_step (cover : Cover_d M S X Y) (hu : M.mem U Y) (pick : Pick_d M S i A T t) :
    ∃ W, M.mem W Y ∧ M.MemberSubset U W ∧ Pick_d M W i A T t := by
  obtain_dep ⟨x,y,⟨v,key,hv⟩,xy,yt⟩ := pick
  obtain_dep ⟨V,hV,vV⟩ := cover.2.2.2.2 v hv
  obtain_dep ⟨W,hW,uw,vw⟩ := cover.2.2.2.1 U hu V hV
  exact ⟨W,hW,uw,x,y,⟨v,key,vw _ vV⟩,xy,yt⟩

theoremₛ occurs_at (mat : Grid_d pairs w b δ X L)
    (lo : Occurs_d M L i r U) (hi : Cell_d M L S F G)
    (us : M.MemberSubset U S) (hd : ent i D F) (hv : ent i V G) : M.mem r D := by
  obtain_dep ⟨H,K,B,R,c,hb,hr,rb⟩ := lo
  have sys := ((mat.2.2.1 S F G).mp hi).2.1
  exact (mat.2.2.2 U S H K F G c hi us i ((sys.conditions.2.2 i).mpr ⟨D,hd⟩)
    B R D V hb hr hd hv).1 r rb

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover

theoremₛ down_mem (h : Down_d M Y L i r) (hd : ent i D F) (hv : ent i V G) : M.mem r D := by
  obtain_dep ⟨U,hu,lo⟩ := h
  exact occurs_at Z mat lo crown (cover.2.2.1 U hu) hd hv

omit crown cover in
theoremₛ down_later (hj : M.mem j δ) (le : M.MemberSubset i j) (h : Down_d M Y L i r) :
    Down_d M Y L j r := by
  obtain_dep ⟨U,hu,H,K,B,R,c,hb,hr,rb⟩ := h
  have sys := ((mat.2.2.1 U H K).mp c).2.1
  obtain_dep ⟨D,hd⟩ := (sys.conditions.2.2 j).mp hj
  obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 j).mp hj
  exact ⟨U,hu,H,K,D,V,c,hd,hv,(sys.links i j B R D V hb hr hd hv le).mem _ rb⟩

omit crown in
theoremₛ base_down (hi : M.mem i δ) : Down_d M Y L i b := by
  obtain_dep ⟨U,hu⟩ := cover.1
  obtain_dep ⟨H,K,c⟩ := (mat.2.1 U (cover.2.1 U hu)).2
  have sys := ((mat.2.2.1 U H K).mp c).2.1
  obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 i).mp hi
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 i).mp hi
  exact ⟨U,hu,H,K,B,R,c,hb,hr,(sys.stages i B R hb hr).base⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
