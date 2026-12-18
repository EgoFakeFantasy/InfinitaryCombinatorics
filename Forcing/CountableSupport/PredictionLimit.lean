import PredictionProject

/-! Both limit cases of the finite-support argument. A countable cofinal set captures a cofinal subfamily of the attachments in one prefix. Otherwise capture the deciding antichains and project every attachment. -/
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
variable (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (lim : M.IsLimitOrdinal γ)
    (hd : ent γ D F) (hv : ent γ V G)
include hw sys fs lim hd hv

theoremₛ early_flood (target : Target_d pairs w κ) (bad : Flood_d M κ D f)
    (size : card X w) (co : Often_d M γ X) :
    ∃ i B, M.mem i γ ∧ ent i B F ∧ Flood_d M κ B f := by
  obtainₛ U,cut := ⟪i ∈ κ | ∃ p ∈ D, entry_sat_l(i,p,f)⟫
  have cu : Often_d M κ U := by
    refine ⟨fun i hi => ((cut i).mp hi).1,fun a ha => ?_⟩
    obtain_dep ⟨i,hi,ai,h⟩ := bad a ha
    exact ⟨i,(cut i).mpr ⟨hi,h⟩,ai⟩
  obtainₛ W,un := ⟪κ ∪ X⟫
  obtainₛ T,_r,edge := ⟪i, j ∈ W | ∃ B, entry_sat_l(j,B,F) ∧ ∃ p ∈ B, entry_sat_l(i,p,f)⟫ using pairs
  obtain_dep ⟨j,Y,hj,cy,hit⟩ := pigeonhole Z target.1 target.2 size cu (T := T) (by
    intro i hi
    obtain_dep ⟨ik,p,hp,ip⟩ := (cut i).mp hi
    obtain_dep ⟨a,A,R,ha,hA,hr,pa⟩ := earlier Z hw sys fs lim hd hv hp
    obtain_dep ⟨j,hj,aj⟩ := co.2 a ha
    obtain_dep ⟨B,J,hb,hj'⟩ := prefix_rows Z sys hd (co.1 j hj)
    have link := sys.links _ _ _ _ _ _ hA hr hb hj'
      ((lim.1.mem (co.1 j hj)).transitive.memberSubset aj)
    exact ⟨j,hj,(edge i j).mpr ⟨(un i).mpr (.inl ik),(un j).mpr (.inr hj),B,hb,p,link.mem p pa,ip⟩⟩)
  obtain_dep ⟨B,_,hb,_⟩ := prefix_rows Z sys hd (co.1 j hj)
  refine ⟨j,B,co.1 j hj,hb,fun a ha => ?_⟩
  obtain_dep ⟨i,hi,ai⟩ := cy.2 a ha
  obtain_dep ⟨_,_,C,hc,p,hp,ip⟩ := (edge i j).mp (hit i hi).2
  have eq := sys.conditions.2.1.2 j C B hc hb
  exact ⟨i,cy.1 i hi,ai,p,eq ▸ hp,ip⟩

theoremₛ limit (target : Target_d pairs w κ) (kg : M.mem κ γ) (cc : Ccc_d M pairs w D V D)
    (prev : ∀ i, M.mem i γ → M.MemberSubset κ i → ∀ B R, ent i B F → ent i R G →
      Resists_d M w κ b t P L B R A) :
    Resists_d M w κ b t P L D V A := by
  have O := (sys.stages _ _ _ hd hv).order
  intro d hd' k hk f bad block
  by_cases short : ∃ X, card X w ∧ Often_d M γ X
  · obtain_dep ⟨X,sz,co⟩ := short
    obtain_dep ⟨a,C,ha,hc,low⟩ := early_flood Z hw sys fs lim hd hv target bad sz co
    obtain_dep ⟨i,hi,ki,ai⟩ := above Z lim kg ha
    obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hi
    obtain_dep ⟨_,J,_,hj⟩ := prefix_rows Z sys hd ha
    have sub := (sys.links _ _ _ _ _ _ hc hj hb hr ((lim.1.mem hi).transitive.memberSubset ai)).mem
    apply prev i hi ((lim.1.mem hi).transitive.memberSubset ki) B R hb hr d hd' k hk f _ (restrict_controls Z O
      (sys.links _ _ _ _ _ _ hb hr hd hv (lim.1.transitive.memberSubset hi)) block)
    intro r h
    obtain_dep ⟨j,hj',rj,p,hp,jp⟩ := low r h
    exact ⟨j,hj',rj,p,sub p hp,jp⟩
  obtain_dep ⟨S,sub,sz,pick⟩ := options Z hw O cc block
  obtain_dep ⟨a,C,J,ha,hc,hj,incl⟩ := capture Z hw sys fs lim hd hv
    (fun X h g => short ⟨X,h,g⟩) sub sz
  obtain_dep ⟨i,hi,ki,ai⟩ := above Z lim kg ha
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hi
  have cb := (sys.links _ _ _ _ _ _ hc hj hb hr ((lim.1.mem hi).transitive.memberSubset ai)).mem
  have link := sys.links _ _ _ _ _ _ hb hr hd hv (lim.1.transitive.memberSubset hi)
  obtain_dep ⟨g,hg,control⟩ := project Z O link bad
    (early O (of_link Z link) (fun x hx => cb x (incl x hx)) pick)
  exact prev i hi ((lim.1.mem hi).transitive.memberSubset ki) B R hb hr d hd' k hk g hg control

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
