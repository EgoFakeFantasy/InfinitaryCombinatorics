import GuardrailLine

/-! Away from the root the trial labels disappear. At a root the whole sequence has the prescribed color. -/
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
variable (rows : Rows_d pairs w b P δ E) (paint : Tint_d M b P E Y C T Q)
    (static : Static_d M δ P A C) (cat : Catalog_d pairs w E T Q h X)
    (fh : func h δ Y) (hi : M.mem i δ) (ic : ent i c h)
include rows paint cat

theoremₛ dichotomy (hy : M.mem y X) (table : Sheet_d M w b P X i S) :
    Fades_d M w P S y ∨ ∃ f, Line_d pairs w P b y i f := by
  obtain ⟨fn,⟨R,_,dr⟩,_⟩ := (cat y).mp hy
  rcases Classical.em (M.mem i R) with hr | hr
  · right
    obtainₛ L,_r,f,ff,law := ⟪k ∈ w ↦ z | z ∈ P ∧ Label_d(b,y,i,k,z)⟫ using pairs
    case total =>
      intro k hk
      obtain_dep ⟨p,hp,kp'⟩ := fn.2.2 k hk
      obtain_dep ⟨s,is'⟩ := (paint.1 p hp i).mp (dr.1 k hk p kp' i hr)
      obtain_dep ⟨z,hz,cs⟩ := label Z ((rows p).mp hp).2 is'
      exact ⟨z,hz,p,s,kp',is',cs⟩
    case unique => exact fun _ _ _ _ l r => label_unique Z rows fn l.2 r.2
    refine ⟨f,⟨ff.1,ff.2.1,?_⟩,fun k z kz => ((law k z).mp kz).2.2⟩
    intro k hk
    obtain_dep ⟨z,_,kz⟩ := ff.2.2 k hk
    exact ⟨z,((law k z).mp kz).2.1,kz⟩
  left
  obtain_dep ⟨n,hn,tail⟩ := dr.2 i hr
  refine ⟨n,hn,fun k hk nk z hz mark => ?_⟩
  obtain_dep ⟨p,s,kp',is',_⟩ := (sheet_iff Z table hy hk hz).mp mark
  exact tail k hk nk p kp' ((paint.1 p (fn.output_mem_of_pairMember kp') i).mpr ⟨s,is'⟩)

include static fh hi ic

theoremₛ label_color (hy : M.mem y X) (hz : M.mem z P) (l : Label_d M b y i k z) :
    ent z c A := by
  obtain ⟨fn,_,fit⟩ := (cat y).mp hy
  obtain_dep ⟨p,s,kp',is',cs⟩ := l
  have hp := fn.output_mem_of_pairMember kp'
  obtain_dep ⟨a,ia,ok⟩ := fit k (fn.input_mem_of_pairMember kp') p kp' i
    ((paint.1 p hp i).mpr ⟨s,is'⟩)
  have eq := fh.1.2 i a c ia ic
  subst a
  obtain_dep ⟨_,u,_,col,r,cr,ir⟩ := (paint.2 p hp i c).mp ok
  have same := label_unique Z rows fn (show Label_d M b y i k z from ⟨p,s,kp',is',cs⟩)
    (show Label_d M b y i k u from ⟨p,r,kp',ir,cr⟩)
  subst u
  exact (static i hi z hz c).mp col

end Guardrail
end InfinitaryCombinatorics.CountableSupport
