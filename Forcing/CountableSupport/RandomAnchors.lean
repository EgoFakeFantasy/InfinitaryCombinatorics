import RandomThread

/-! Reading each anchor and each list at the fused condition. -/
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
/-- Acceptance as a statement about the value of the particular
name. A hit somewhere in the same dense set would not suffice. -/
def Accepted (b D V q τ : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → Ω q →
    ∀ e : M.Domain → (extension_l M zf D V D Ω).Domain,
      (∀ a c, Check_d M b a c → Qval_d M D V D Ω c (e a)) →
        ∃ p, Ω p ∧ Qval_d M D V D Ω τ (e p)

theoremₛ accepted (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (name : Name_d M B τ) (hq : M.mem q D)
    (rest : M.IsRestrictionOf pairs m q α) (quot : Row_quot_d pairs α B b D N K)
    (member : Mem_force_d M B R B m τ K)
    (lower : Row_quot_lower_d pairs α B R b D V N τ m q) :
    Accepted Z b D V q τ := by
  intro U gen gq e chk
  obtain_dep ⟨γ,gn⟩ := gname_exists_l zf (link.mem b row.base)
  obtain_dep ⟨G,gv⟩ := name_value_l (R := V) (z := D) (U := U) gn.1
  obtain_dep ⟨y,val⟩ := name_value_l (R := V) (z := D) (U := U) (row_name_l link name)
  have yes := row_quot_accept_l zf row.order O link name hq rest quot member gn lower
  obtain ⟨r,gr,rfl⟩ := (gname_value_l zf O gen gn gv e chk y).mp
    ((qval_mem_forcing_l O zf gen val gv).mp ⟨q,gq,yes⟩)
  exact ⟨r,gr,val⟩

structure Aligned (w b δ F T γ D V N A L Q E J x W G H q : M.Domain) : Prop where
  hw : M.IsOmega w
  sys : Row_system_d pairs δ F T b
  hd : ent γ D F
  hv : ent γ V T
  hq : M.mem q D
  alpha : Alphabet_d pairs w E
  part : Partition_d pairs w J
  bank : Stock_d M w D V Q
  sequence : ∃ γ₀, M.IsCofinalOrdinalSequence pairs A w γ₀
  idx : ∀ i a, ent i a A → M.mem a N ∧ M.mem a γ
  run : Run Z w b F T D V N A L Q E J x W G
  projected : ∀ i z y θ, ent i z G → KPair_d M z y θ → ent i y H
  fused : Fused pairs F T b D V N A H q

namespace Aligned
variable (a₀ : Aligned Z w b δ F T γ D V N A L Q E J x W G H q)
include a₀

theoremₛ at_frame (iz : ent i z G) (key : KPair_d M z y θ)
    (ia : ent i α A) (hb : ent α B F) (hr : ent α R T) (code : KPair_d M y m τ) :
    Row_link_d pairs α B R D V ∧ ent q m V ∧ Name_d M B τ ∧ Accepted Z b D V q τ ∧
      ∃ K, Row_quot_d pairs α B b D N K ∧ Mem_force_d M B R B m τ K ∧
        Eligible_d (M := M) inList (Definable.nilEnv b) w b B R D V Q N m τ θ := by
  have sys := a₀.sys
  obtain_dep ⟨_,cof⟩ := a₀.sequence
  obtain_dep ⟨y',θ',β,C,S,s,σ,K,_,key',ib,hc,hs,_,code',clear,name,quot,hit,valid,_⟩ := a₀.run.state i z iz
  obtain ⟨yy,tt⟩ := kpair_injective_l M key' key
  subst y' θ'
  obtain ⟨mm,ss⟩ := kpair_injective_l M code' code
  subst s σ
  have eq := cof.isSetFunctionFromTo.1.2 i β α ib ia
  subst β
  have bc := sys.conditions.2.1.2 α C B hc hb
  have sr := sys.relations.2.1.2 α S R hs hr
  subst C S
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D,a₀.hd⟩)
  have link := sys.links α γ B R D V hb hr a₀.hd a₀.hv (ord.transitive.memberSubset (a₀.idx i α ia).2)
  obtain ⟨rest,low⟩ := a₀.fused i y α B R m τ (a₀.projected i z y θ iz key) ia hb hr code hit.1 name
  exact ⟨link,link.below q m a₀.hq rest,name,
    accepted Z (sys.stages α B R hb hr) (sys.stages γ D V a₀.hd a₀.hv).order link name a₀.hq
      rest quot hit low,K,quot,hit,valid⟩

theoremₛ terminal_name (iz : ent i z G) (key : KPair_d M z y θ) : Name_d M D θ := by
  obtain_dep ⟨_,_,α,B,R,m,τ,_,_,key',ia,hb,hr,_,code,_⟩ := a₀.run.state i z iz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key' key
  obtain_dep ⟨link,_,_,_,_,_,_,input⟩ := at_frame Z a₀ iz key ia hb hr code
  exact row_name_l link input.1
end Aligned

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
