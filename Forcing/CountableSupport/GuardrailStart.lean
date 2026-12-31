import GuardrailDisplay
import GuardrailFair

/-! Assemble the root limit as a genuine condition before meeting any dense sets. -/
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
theoremₛ Extension.start (ext : Extension pairs i j b t P D V B R W)
    (good : Good_d pairs w i b t P D V X K J W)
    (root : Rooted_d pairs w δ X K P) (hi : M.mem i δ)
    (start : Starts_d M i b t P D V X K) : Starts_d M j b t P B R X K := by
  intro y hy
  obtain_dep ⟨r,hr,cover⟩ := start y hy
  by_cases assigned : ∃ z, M.mem z P ∧ Letter_d M K i y z
  · obtain_dep ⟨z,hz,letter⟩ := assigned
    obtain_dep ⟨_,ca,_,next⟩ := ext.factor
    obtain_dep ⟨S,_,_,_,_,sect,_⟩ := good
    obtain_dep ⟨p,hp,tag⟩ := slot Z ext.row ca next hr hz
    refine ⟨p,hp,(ext.cover Z sect hr hz tag).mpr ⟨cover,?_⟩⟩
    intro u hu yu
    have same := (root y hy).2 i hi z hz u hu letter ((sect y u).mpr yu)
    subst u
    exact ((ext.edge Z hr hr hz hz tag tag).mp (ext.ran.order.refl p hp)).2
  refine ⟨r,ext.link.mem _ hr,?_⟩
  intro l hl z hz az u _ tag
  rcases (ext.succ l).mp hl with li | eq
  · exact (before Z ext.link ext.seat hr cover li hz az tag).2
  have e := Z.1.eq_of_same_members l i eq
  subst l
  exact (assigned ⟨z,hz,az⟩).elim

theoremₛ start_limit (hw : M.IsOmega w)
    (sys : Row_system_d pairs δ F G b) (lim : M.IsLimitOrdinal α) (ha : M.mem α δ)
    (hd : ent α D F) (hv : ent α V G) (root : Rooted_d pairs w δ X K P)
    (ih : ∀ i, M.mem i α → ∀ B R, ent i B F → ent i R G →
      Seated_d M i b t P B ∧ Starts_d M i b t P B R X K) :
    Starts_d M α b t P D V X K := by
  intro y hy
  obtain_dep ⟨H,fh,all⟩ := (root y hy).1
  obtainₛ Y,cut := ⟪x ∈ H | x ∈ α⟫
  have fy := ZF.finite_subset_l pairs zf fh (fun x hx => ((cut x).mp hx).1)
  have sup : M.IsUnionOf α α :=
    fun x => ⟨lim.2.2 x,fun ⟨a,h,xa⟩ => lim.1.transitive a h x xa⟩
  obtain_dep ⟨β,hβ,bound⟩ := ZF.finite_union_bound_l pairs zf hw lim.1 sup lim.2.1 fy
    (fun x hx => ((cut x).mp hx).2)
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hβ
  have link := sys.links β α B R D V hb hr hd hv (lim.1.transitive.memberSubset hβ)
  obtain ⟨seat,start⟩ := ih β hβ B R hb hr
  obtain_dep ⟨r,rb,cover⟩ := start y hy
  refine ⟨r,link.mem r rb,?_⟩
  intro i hi z hz az u _ tag
  have ib := bound i ((cut i).mpr ⟨all i (sys.conditions.1.transitive α ha i hi) z hz az,hi⟩)
  exact (before Z link seat rb cover ib hz az tag).2

end Guardrail
end InfinitaryCombinatorics.CountableSupport
