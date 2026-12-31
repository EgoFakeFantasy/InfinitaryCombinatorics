import GuardrailSettling
import GuardrailCoordinate

/-! Intersect the finitely many good sets and realize the surviving requests with one condition. -/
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
variable (hw : M.IsOmega w) (one : Single_d M w X P S)
    (grade : Graded_d pairs w X R S P A c W h) (merge : Amalgam_d pairs w P Q A c)
include hw one grade merge

theoremₛ combine_trials (sub : M.MemberSubset L X) (fl : fin w L) (hk : M.mem k w)
    (hx : M.mem x P)
    (ok : ∀ y, M.mem y L → ∀ z, M.mem z P → Bounding.Mark_d M S y k z → Joint_d M P Q x z) :
    ∃ v, M.mem v P ∧ ent v x Q ∧ Trials_d M P Q S L k v := by
  obtainₛ D,dom := ⟪y ∈ L | ∃ z ∈ P, Bounding.mark_sat_l(S,y,k,z)⟫
  obtainₛ f,fn,law := ⟪y ∈ D ↦ z ∈ P | z ∈ P ∧ Bounding.mark_sat_l(S,y,k,z)⟫ using pairs
  case unique => exact fun y hy _ _ l r => one y (sub y ((dom y).mp hy).1) k hk _ l.1 _ r.1 l.2 r.2
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  have bp : M.MemberSubset B P := fun z hz =>
    ((ran z).mp hz).elim fun _ yz => fn.output_mem_of_pairMember yz
  have fb := ZF.finite_image_l pairs zf hw (ZF.finite_subset_l pairs zf fl
    (show M.MemberSubset D L from fun y hy => ((dom y).mp hy).1))
    (show func f D B from ⟨fn.1,fn.2.1,fun y hy => by
      obtain_dep ⟨z,_,yz⟩ := fn.2.2 y hy
      exact ⟨z,(ran z).mpr ⟨y,yz⟩,yz⟩⟩)
    (fun z hz => ((ran z).mp hz).elim fun y yz => ⟨y,fn.input_mem_of_pairMember yz,yz⟩)
  obtain_dep ⟨v,hv,vx,all⟩ := merge x hx B bp fb (by
    intro z hz
    obtain_dep ⟨y,yz⟩ := (ran z).mp hz
    obtain ⟨hy,hp,m⟩ := (law y z).mp yz
    have yl := ((dom y).mp hy).1
    exact ⟨(grade y (sub y yl)).1 k hk z hp m,ok y yl z hp m⟩)
  exact ⟨v,hv,vx,fun y hy z hz m => all z ((ran z).mpr
    ⟨y,(law y z).mpr ⟨(dom y).mpr ⟨hy,z,hz,m⟩,hz,m⟩⟩)⟩

theoremₛ coordinate (filter : Free pairs w U) (settle : Settles_d pairs w P Q A c W h U)
    (pre : Preord_d M P Q) (top : Top_d (M := M) P Q o) :
    Coordinate_d pairs w X R S P Q U := by
  intro L sub fl
  constructor
  · intro k hk
    obtain_dep ⟨v,hv,_,all⟩ := combine_trials Z hw one grade merge sub fl hk top.1
      (fun _ _ z hz _ => ⟨z,hz,top.2 z hz,pre.1 z hz⟩)
    exact ⟨v,hv,all⟩
  intro x hx root
  let ρ := ((((Definable.nilEnv w).push P).push Q).push S).push x
  let φ : BinarySchema 4 := {
    code := closedₛ openTrials_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y B : φ.denote ρ y B ↔ OpenTrials_d M P Q S x y B :=
    readₛ openTrials_sat_l M Z.1 ((ρ.push y).push B)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,ht,all⟩ := common_set Z hw filter fl φ ρ (by
    intro y hy
    obtain_dep ⟨B,hb,ok⟩ := open_trials Z hw filter one grade settle hx (sub y hy) (root y hy)
    exact ⟨B,hb,(rel y B).mpr ok⟩)
  refine ⟨T,ht,fun k hk => combine_trials Z hw one grade merge sub fl
    (filter.ultra.1.1 T ht k hk) hx (fun y hy => ?_)⟩
  obtain_dep ⟨B,p,kb⟩ := all k hk y hy
  exact (rel y B).mp p k kb

end Guardrail
end InfinitaryCombinatorics.CountableSupport
