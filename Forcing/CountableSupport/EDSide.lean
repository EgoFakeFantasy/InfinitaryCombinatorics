import EDColumns

/-! Merge internally finite lists of promises, allowing repetitions and nonstandard lengths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
theoremₛ enumerate (hw : M.IsOmega w) (tiny : fin w U) (sub : M.MemberSubset U μ) :
    ∃ m v, M.mem m w ∧ func v m μ ∧ ∀ j, M.mem j U ↔ ∃ i, ent i j v := by
  obtain_dep ⟨n,hn,sz⟩ := tiny
  obtain_dep ⟨m,v,hm,_,bij⟩ := ZF.small_enumeration_l pairs zf
    (ZF.omega_cardinal_l pairs zf hw) hn sz
  have fn := bij.1.1
  refine ⟨m,v,hm,⟨fn.1,fn.2.1,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
    exact ⟨j,sub j hj,ij⟩
  intro j
  constructor
  · intro hj
    obtain_dep ⟨i,_,ij⟩ := bij.2 j hj
    exact ⟨i,ij⟩
  rintro ⟨i,ij⟩
  exact fn.output_mem_of_pairMember ij

variable (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
include hw ps

theoremₛ side (hp : M.mem p P) (mem : ∀ j, M.mem j U ↔ M.mem j μ ∧ Uses_d M p j) :
    fin w U := by
  obtain_dep ⟨s,v,c,m,tag,_,_,hm,fn⟩ := unpack Z ps hp
  have onto : func v m U := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
    exact ⟨j,(mem j).mpr ⟨hj,i,(position_iff tag).mpr ij⟩,ij⟩
  apply ZF.finite_image_l pairs zf hw ⟨m,hm,reflexive_size Z m⟩ onto
  intro j hj
  obtain_dep ⟨_,i,ij⟩ := (mem j).mp hj
  have e := (position_iff tag).mp ij
  exact ⟨i,fn.input_mem_of_pairMember e,e⟩

theoremₛ union_sides (sub : M.MemberSubset L P) (tiny : fin w L) :
    ∃ U, M.MemberSubset U μ ∧ fin w U ∧ ∀ p, M.mem p L → ∀ j, Uses_d M p j → M.mem j U := by
  let ρ := Definable.nilEnv μ
  let φ : BinarySchema 0 := {code := closedₛ uses_m (.bound 1) .newest}
  have rel p j : φ.denote ρ p j ↔ Uses_d M p j :=
    readₛ uses_sat_l M Z.1 ((ρ.push p).push j) (.bound 1) .newest
  obtain_dep ⟨_,_,f,fn,law⟩ := ZF.fiber_function_l pairs zf φ ρ L μ
  obtainₛ F,fr := ⟪ranₛ(f)⟫
  have gf : func f L F :=
    ⟨fn.1,fn.2.1,fun p hp => (fn.2.2 p hp).imp fun S a => ⟨(fr S).mpr ⟨p,a.2⟩,a.2⟩⟩
  have ff := ZF.finite_image_l pairs zf hw tiny gf
    (fun S hs => ((fr S).mp hs).imp fun p e => ⟨gf.input_mem_of_pairMember e,e⟩)
  obtainₛ U,un := ⟪⋃F⟫
  refine ⟨U,?_,ZF.finite_union_family_l pairs zf hw ff ?_ un,?_⟩
  · intro j hj
    obtain_dep ⟨S,hs,js⟩ := (un j).mp hj
    obtain_dep ⟨p,e⟩ := (fr S).mp hs
    exact ((((law p S).mp e).2 j).mp js).1
  · intro S hs
    obtain_dep ⟨p,e⟩ := (fr S).mp hs
    obtain ⟨hp,ps'⟩ := (law p S).mp e
    exact side Z hw ps (sub p hp) fun j => (ps' j).trans (and_congr_right fun _ => rel p j)
  intro p hp j use
  obtain_dep ⟨S,hs,e⟩ := gf.2.2 p hp
  obtain_dep ⟨_,_,_,_,tag,_,_,_,gv⟩ := unpack Z ps (sub p hp)
  obtain ⟨i,ij⟩ := use
  exact (un j).mpr ⟨S,hs,(((law p S).mp e).2 j).mpr
    ⟨gv.output_mem_of_pairMember ((position_iff tag).mp ij),(rel p j).mpr ⟨i,ij⟩⟩⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
