import RandomLate
import RandomRelayLift

/-! Reading the transition in the final extension, both at a fixed cutoff and uniformly in the cutoff. -/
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
namespace Aligned
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (a₀ : Aligned Z w b δ F T γ D V N A L Q E J x W G H q)
include onto a₀

theoremₛ passage (ij : M.SuccessorOf j i) (iz : ent i z G) (jt : ent j t G)
    (key : KPair_d M z y θ) (new : KPair_d M t a ε) :
    (∀ d, Succeeds Z w b D V Q E J x d q ε → Succeeds Z w b D V Q E J x d q θ) ∧
    ((∀ d, M.mem d w → Succeeds Z w b D V Q E J x d q ε) →
      Succeeds Z w b D V Q E J x w q θ ∧
      ∃ U, ent i U W ∧ ∀ Ω, Generic_d M D V D Ω → Ω q → Misses pairs w E J x U Ω) := by
  obtain_dep ⟨y',θ',a',ε',zy,ta,_,j',α,B,R,β,C,S,Y,U,m,τ,s,σ,ij',ia,hb,hr,jb,hc,hs,_,iu,
    code,cs,_,record⟩ := a₀.run.edge i j z t ij iz jt
  have jj := ij.eq Z.1 ij'
  subst j'
  obtain ⟨yy,tt⟩ := kpair_injective_l M zy key
  obtain ⟨aa,ee⟩ := kpair_injective_l M ta new
  subst y' θ' a' ε'
  obtain_dep ⟨_,_,_,_,_,_,_,input⟩ := at_frame Z a₀ iz key ia hb hr code
  obtain_dep ⟨link,qs,ns,_,K,quot,hit,_⟩ := at_frame Z a₀ jt new jb hc hs cs
  obtain_dep ⟨_,cof⟩ := a₀.sequence
  have fn := cof.isSetFunctionFromTo
  have lt := cof.isIncreasing.2 i (fn.input_mem_of_pairMember ia) j
    (fn.input_mem_of_pairMember jb) ij.predecessor_mem α β ia jb
  have first := a₀.sys.links α β B R C S hb hr hc hs
    ((cof.1.1.mem (fn.output_mem_of_pairMember jb)).transitive.memberSubset lt)
  have next := a₀.sys.stages β C S hc hs
  have fin := a₀.sys.stages γ D V a₀.hd a₀.hv
  have nt := row_name_l first input.1
  obtain ⟨valid,tr⟩ := read_record Z a₀.hw a₀.alpha next link quot ns hit nt (Definable.nilEnv b) record
  refine ⟨fun _ => success_before Z a₀.part next fin.order link quot ns hit nt a₀.bank valid tr qs,?_⟩
  intro good
  have both {Ω} (gen : Generic_d M D V D Ω) (gq : Ω q)
      (e : M.Domain → (extension_l M zf D V D Ω).Domain)
      (chk : ∀ a c, Check_d M b a c → Qval_d M D V D Ω c (e a))
      {X} (vx : Qval_d M D V D Ω θ X) :
      Outcome Z e w Q E J x w Ω X ∧ Misses pairs w E J x U Ω := by
    obtain_dep ⟨F',vf⟩ := name_value_l (R := V) (z := D) (U := Ω) (row_name_l link valid.1)
    have ez := preserves_zfc_l fin.order Z gen
    have gs := gen.upward q s gq (link.mem s hit.1) qs
    obtain ⟨funF,rel⟩ := final_relay Z next fin.order link quot ns hit nt valid tr gen gs ez e chk vx vf
    obtain ⟨_,inj⟩ := check_info Z fin gen (gen.upward q b gq fin.base (fin.top q a₀.hq)) e chk
    exact uniform_tail Z ez e inj a₀.hw a₀.part fin.order a₀.bank gen funF rel
      (fun d hd => good d hd Ω gen gq e chk F' vf)
  refine ⟨fun _ gen gq e chk _ vx => (both gen gq e chk vx).1,U,iu,?_⟩
  intro Ω gen gq
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l fin.order zf gen (gen.upward q b gq fin.base (fin.top q a₀.hq))
  obtain_dep ⟨X,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) (row_name_l link nt)
  exact (both gen gq e chk vx).2
end Aligned

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
