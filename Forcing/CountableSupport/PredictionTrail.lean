import PredictionActive

/-! Trace a cofinal relation of conditions into the prefix extension. A single active label can have many ground witnesses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
section
variable (M : Structure.{u})
set_predicate Attached_d / attached_m (α b t B R f i x p) in M :=
  ⟪∃ u ∈ B, Matrix.slotAt_sat_l(α,b,t,p,x,u) ∧
    ∃ q ∈ B, entry_sat_l(i,q,f) ∧ entry_sat_l(u,q,R)⟫

set_predicate Trail_d / trail_m (κ α b t P D B R f T) in M :=
  ⟪∀ i ∈ κ, ∀ x ∈ P, ∀ p ∈ D,
    Bounding.mark_sat_l(T,i,x,p) ↔ Attached_d(α,b,t,B,R,f,i,x,p)⟫
end

include Z in
theoremₛ trail (κ α b t P D B R f : M.Domain) :
    ∃ T, Trail_d M κ α b t P D B R f T := by
  obtainₛ X,box := ⟪κ × P⟫ using pairs
  obtainₛ Y,un := ⟪X ∪ D⟫
  obtainₛ T,_r,edge := ⟪u, p ∈ Y | ∃ i x, kpair_sat_l(u,i,x) ∧
    Attached_d(α,b,t,B,R,f,i,x,p)⟫ using pairs
  refine ⟨T,fun i hi x hx p hp => ?_⟩
  constructor
  · rintro ⟨u,tag,up⟩
    obtain_dep ⟨_,_,j,y,key,ok⟩ := (edge u p).mp up
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ok
  intro ok
  obtain_dep ⟨u,tag⟩ := pairs.total i x
  exact ⟨u,tag,(edge u p).mpr ⟨(un _).mpr (.inl ((box u).mpr ⟨i,hi,x,hx,tag⟩)),
    (un _).mpr (.inr hp),i,x,tag,ok⟩⟩

variable (ext : Extension pairs α β b t P D V B R W)
include ext

theoremₛ trail_generic (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (target : Target_d pairs w κ) (cc : Ccc_d M pairs w D V D) (bad : Flood_d M κ B f) :
    ∃ Ω, Generic_d M D V D Ω ∧ ∀ a, M.mem a κ →
      ∃ i, M.mem i κ ∧ M.mem a i ∧
        ∃ x, M.mem x P ∧ ∃ p, Ω p ∧ Attached_d M α b t B R f i x p := by
  obtainₛ X,un := ⟪κ ∪ D⟫
  obtainₛ g,_r,edge := ⟪i, p ∈ X | ∃ x ∈ P, Attached_d(α,b,t,B,R,f,i,x,p)⟫ using pairs
  obtain_dep ⟨_,ca,named,next⟩ := ext.factor
  obtain_dep ⟨Ω,gen,tail⟩ := active Z enum onto target ext.row.order cc (f := g) (by
    intro a ha
    obtain_dep ⟨i,hi,ai,q,hq,iq⟩ := bad a ha
    obtain_dep ⟨p,x,u,hp,hx,hu,tag,uq⟩ := slot_dense Z ext.row ca next named hq
    exact ⟨i,hi,ai,p,hp,(edge i p).mpr ⟨(un i).mpr (.inl hi),(un p).mpr (.inr hp),
      x,hx,u,hu,tag,q,hq,iq,uq⟩⟩)
  refine ⟨Ω,gen,fun a ha => ?_⟩
  obtain_dep ⟨i,hi,ai,p,gp,ip⟩ := tail a ha
  obtain_dep ⟨_,_,x,hx,ok⟩ := (edge i p).mp ip
  exact ⟨i,hi,ai,x,hx,p,gp,ok⟩

omit ext in
include Z in
theoremₛ active_relation {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (j₀ : M.Domain → K₀.Domain) (one : Function.Injective j₀)
    (all : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
    (gen : Generic_d M D V D Ω) {G₀ : K₀.Domain}
    (filter : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ j₀ p = x)
    (table : Trail_d M κ α b t P D B R f T) :
    ∃ h, ∀ i, M.mem i κ → ∀ x, M.mem x P →
      (Entry_d K₀ (j₀ i) (j₀ x) h ↔ ∃ p, Ω p ∧ Attached_d M α b t B R f i x p) := by
  have mem {a b} : K₀.mem (j₀ a) (j₀ b) ↔ M.mem a b := image_member_l j₀ one all
  let k' := j₀ κ
  let p' := j₀ P
  let t' := j₀ T
  obtainₛ Y,un := ⟪k' ∪ p'⟫ using (pairing C₀)
  obtainₛ h,_r,edge := ⟪i, x ∈ Y | ∃ p ∈ G₀, Bounding.mark_sat_l(t',i,x,p)⟫ using (pairing C₀)
  refine ⟨h,fun i hi x hx => ?_⟩
  constructor
  · intro ix
    obtain_dep ⟨_,_,p,hp,m⟩ := (edge _ _).mp ix
    obtain ⟨u,gu,rfl⟩ := (filter p).mp hp
    exact ⟨u,gu,(table i hi x hx u (gen.proper u gu).1).mp ((image_mark Z C₀ j₀ one all).mp m)⟩
  rintro ⟨p,gp,ok⟩
  exact (edge _ _).mpr ⟨(un _).mpr (.inl (mem.mpr hi)),(un _).mpr (.inr (mem.mpr hx)),
    j₀ p,(filter _).mpr ⟨p,gp,rfl⟩,(image_mark Z C₀ j₀ one all).mpr
      ((table i hi x hx p (gen.proper p gp).1).mpr ok)⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
