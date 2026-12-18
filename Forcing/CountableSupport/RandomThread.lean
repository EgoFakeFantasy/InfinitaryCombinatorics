import RandomSerial

/-! Projection of the enriched internal sequence to the upstream proper thread. -/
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
variable (M : Structure.{u}) in
set_predicate First_d / first_m (G i y) in M :=
  ⟪∃ z θ, entry_sat_l(i,z,G) ∧ kpair_sat_l(z,y,θ)⟫

variable (run : Run Z w b F T D V N A L Q E J x W G)
include run

theoremₛ project_thread :
    ∃ X H, func H w X ∧ (∀ i z y θ, ent i z G → KPair_d M z y θ → ent i y H) ∧
      (∀ i y, ent i y H → Row_pr_thread_d pairs F T b D N A i y) ∧
      ∀ i j y a, M.SuccessorOf j i → ent i y H → ent j a H →
        Row_pr_advance_d pairs F T b D V N A L i y a := by
  let ρ := (Definable.nilEnv w).push G
  let φ : BinarySchema 1 := {
    code := closedₛ first_m (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ First_d M G i y :=
    readₛ first_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,seq⟩ := run.funcG
  obtain_dep ⟨X,cover⟩ := ZF.collection_exists_d zf φ ρ w (by
    intro i hi
    obtain_dep ⟨z,_,iz⟩ := seq.2.2 i hi
    obtain_dep ⟨y,θ,_,_,_,_,_,_,_,key,_⟩ := run.state i z iz
    exact ⟨y,(rel i y).mpr ⟨z,θ,iz,key⟩⟩)
  obtain_dep ⟨H,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := X) cover
  have first {i y} (iy : ent i y H) := (rel i y).mp (sel i y iy)
  refine ⟨X,H,fn,?_,?_,?_⟩
  · intro i z y θ iz key
    obtain_dep ⟨a,_,ia⟩ := fn.2.2 i (seq.input_mem_of_pairMember iz)
    obtain_dep ⟨t,_,it',code⟩ := first ia
    have eq := seq.1.2 _ _ _ iz it'
    subst t
    exact (kpair_injective_l M code key).1 ▸ ia
  · intro i y iy
    obtain_dep ⟨z,_,iz,zy⟩ := first iy
    obtain_dep ⟨a,_,α,B,R,m,τ,K,_,key,ia,hb,hr,_,code,clear,name,quot,hit,_⟩ := run.state i z iz
    have eq := (kpair_injective_l M key zy).1
    subst a
    exact ⟨α,B,R,ia,hb,hr,m,τ,K,code,clear.1,name,quot,hit⟩
  intro i j y a ij iy ja
  obtain_dep ⟨z,_,iz,zy⟩ := first iy
  obtain_dep ⟨t,_,jt,ta⟩ := first ja
  obtain_dep ⟨u,_,v,_,zu,tv,mv,_⟩ := run.edge i j z t ij iz jt
  have eq := (kpair_injective_l M zu zy).1
  have eq' := (kpair_injective_l M tv ta).1
  subst u v
  exact mv

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
