import RandomSchedule
import ThreadFusion
import RandomStrict
import RandomPivotMove

/-! Proper states with a list of tests, a prescribed dense hit and a new column at each transition. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
/- The first coordinate is an ordinary YesMetaZFC proper state.
The second is the name of a list. The next pivot can be chosen
without looking at the next prefix. -/
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (φ : Formula 1 5) (ψ : UnarySchema 4) (ζ : UnarySchema 3) in
set_predicate Frame_d / frame_m (ρ:assign[0] w b F T D V N A L Q E J x i z) in M using I, hE, φ, ψ, ζ :=
  ⟪∃ y θ α B R m τ K Y, kpair_sat_l(z,y,θ) ∧ entry_sat_l(i,α,A) ∧
    entry_sat_l(α,B,F) ∧ entry_sat_l(α,R,T) ∧ entry_sat_l(i,Y,L) ∧ kpair_sat_l(y,m,τ) ∧
    Clear_d(ρ,w,b,B,R,N,E,J,x,m) ∧ name_sat_l(B,τ) ∧ row_quot_sat_l(α,B,b,D,N,K) ∧
    mem_force_sat_l(B,R,B,m,τ,K) ∧ Eligible_d(ρ,w,b,B,R,D,V,Q,N,m,τ,θ) ∧
    ∃ σ ν η, Pivot_d(ρ,b,B,R,m,i,τ,θ,σ) ∧ mem_force_sat_l(B,R,B,m,σ,K) ∧
      Eligible_d(ρ,w,b,B,R,D,V,Q,N,m,σ,θ) ∧ check_sat_l(b,V,ν) ∧ check_sat_l(b,Y,η) ∧
      mem_force_sat_l(B,R,B,m,σ,η) ∧ rel_force_sat_l(B,R,B,ν,m,σ,τ)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ζ : UnarySchema 3) (ξ : UnarySchema 6) in
set_predicate Edge_d / edge_m (ρ:assign[0] w b F T D V N A L Q E J x W i z t) in M using I, hE, ζ, ξ :=
  ⟪∃ y θ a ε, kpair_sat_l(z,y,θ) ∧ kpair_sat_l(t,a,ε) ∧ row_pr_advance_sat_l(F,T,b,D,V,N,A,L,i,y,a) ∧
    ∃ j α B R β C S Y U m τ s σ, Formula.satisfies_isSuccessor_iff(j,i) ∧
      entry_sat_l(i,α,A) ∧ entry_sat_l(α,B,F) ∧ entry_sat_l(α,R,T) ∧
      entry_sat_l(j,β,A) ∧ entry_sat_l(β,C,F) ∧ entry_sat_l(β,S,T) ∧
      entry_sat_l(j,Y,L) ∧ entry_sat_l(i,U,W) ∧ kpair_sat_l(y,m,τ) ∧ kpair_sat_l(a,s,σ) ∧
      Pivot_d(ρ,b,B,R,m,i,τ,θ,σ) ∧ Record_d(ρ,w,b,C,S,D,V,Q,N,E,J,x,j,Y,U,s,σ,θ,ε)⟫

theoremₛ frame (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F T b)
    (ia : ent i α A) (hb : ent α B F) (hr : ent α R T) (iy : ent i Y L)
    (link : Row_link_d pairs α B R D V)
    (key : KPair_d M z y θ) (code : KPair_d M y m τ)
    (master : Mstr_d M B R B N m) (keep : Master Z w b B R N E J x m)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (valid : Valid Z w b B R D V Q N m τ θ)
    (prepared : PreparedList Z w b B R D V Q N i Y m τ θ) :
    Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x i z := by
  let env := Definable.nilEnv b
  have row := sys.stages α B R hb hr
  obtain_dep ⟨σ,pivot⟩ := choose_pivot Z enum onto row link quot name hit valid.1 prepared env
  obtain_dep ⟨sk,choice,ν,η,cv,cy,meet,low⟩ :=
    pivot_move Z enum onto row link quot name hit valid.1 prepared env pivot
  exact ⟨y,θ,α,B,R,m,τ,K,Y,key,ia,hb,hr,iy,code,(clear_iff Z enum onto row).mpr ⟨master,keep⟩,
    name,quot,hit,(eligible_iff Z enum onto row link quot name hit env).mpr valid,σ,ν,η,pivot,sk,
    (eligible_iff Z enum onto row link quot pivot.1 sk env).mpr choice,cv,cy,meet,low⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
