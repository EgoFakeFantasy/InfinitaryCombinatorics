import DiagramTransport
import DiagramRelations

/-! The two Baire relations on graphs of actual total functions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
theoremₛ presents_functions {ψ : BinarySchema 1} {R₀ : M.Domain → M.Domain → Prop}
    (rect : prod N w w)
    (test : ∀ x y, FormulaAt_d M ψ c x y ↔ (func x w w → func y w w ∧ R₀ x y)) :
    Presents Z ψ c N N (WidthCoding.functions pairs w R₀) := by
  intro X Y T px py rel
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ f,id' := ⟪idₛ(w)⟫ using pairs
  exact padding Z (S₀ := WidthCoding.functions pairs w R₀) space space
    ⟨f,id'.1.1⟩ ⟨f,id'.1.1⟩ (fun x fx => (px x).mpr (graph_sub Z rect fx))
    (fun y fy => (py y).mpr (graph_sub Z rect fy))
    (fun x hx y hy => (rel x hx y hy).trans (test x y))

theoremₛ presents_difference (rect : prod N w w) :
    Presents Z difference w N N
      (WidthCoding.functions pairs w (fun x y => ¬ Stem.Matches_d M w x y)) :=
  presents_functions Z rect (fun _ _ => read_difference Z)

theoremₛ presents_domination (hw : M.IsOmega w) (rect : prod N w w) :
    Presents Z domination w N N (WidthCoding.functions pairs w (Values.Eventually_d M w)) :=
  presents_functions Z rect (fun _ _ => domination_iff Z hw)

theoremₛ relation_iff (rect : prod N w w) :
    M.MemberSubset s N ↔ M.IsSetRelationOn pairs s w := by
  constructor
  · intro sub
    constructor
    · intro p hp
      obtain_dep ⟨x,_,y,_,key⟩ := (rect p).mp (sub p hp)
      exact ⟨x,y,key⟩
    rintro x y ⟨p,key,hp⟩
    obtain_dep ⟨a,ha,b,hb,tag⟩ := (rect p).mp (sub p hp)
    obtain ⟨rfl,rfl⟩ := pairs.injective key tag
    exact ⟨ha,hb⟩
  intro rel p hp
  obtain_dep ⟨x,y,key⟩ := rel.1 p hp
  obtain ⟨hx,hy⟩ := rel.2 x y ⟨p,key,hp⟩
  exact (rect p).mpr ⟨x,hx,y,hy,key⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
