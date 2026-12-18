import RandomBackward

/-! Passing every test in the lifted hull at the limit. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
namespace Aligned
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (a₀ : Aligned Z w b δ F T γ D V N A L Q E J x W G H q)
include onto a₀

theoremₛ whole (iz : ent i z G) (key : KPair_d M z y θ) :
    Succeeds Z w b D V Q E J x w q θ ∧
    ∃ U, ent i U W ∧ ∀ Ω, Generic_d M D V D Ω → Ω q → Misses pairs w E J x U Ω := by
  obtain_dep ⟨_,seq⟩ := a₀.run.funcG
  obtain_dep ⟨j,ij,hj⟩ := a₀.hw.1.2 i (seq.input_mem_of_pairMember iz)
  obtain_dep ⟨t,_,jt⟩ := seq.2.2 j hj
  obtain_dep ⟨a,ε,_,_,_,_,_,_,_,new,_⟩ := a₀.run.state j t jt
  exact (passage Z enum onto a₀ ij iz jt key new).2 (every_cutoff Z enum onto a₀ jt new)

theoremₛ protect (sch : Schedule pairs w b D V N Q L W) (tests : Tests Z w b D V N)
    (xw : M.MemberSubset x w) (master : Mstr_d M D V D N q) :
    Master Z w b D V N E J x q := by
  intro Ω gen gq
  apply tests q master Ω gen gq E J x a₀.alpha xw
  intro U un dec
  obtain_dep ⟨i,hi,iu⟩ := sch.all U ((a₀.bank U).mpr dec) un
  obtain_dep ⟨_,seq⟩ := a₀.run.funcG
  obtain_dep ⟨z,_,iz⟩ := seq.2.2 i hi
  obtain_dep ⟨y,θ,_,_,_,_,_,_,_,key,_⟩ := a₀.run.state i z iz
  obtain_dep ⟨T,it',miss⟩ := (whole Z enum onto a₀ iz key).2
  obtain_dep ⟨_,f⟩ := sch.tests
  have eq := f.1.2 i T U it' iu
  subst T
  exact miss Ω gen gq
end Aligned

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
