import RandomContinuation

/-! Joining two windows by compatibility of decisions in the generic. -/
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
/-- The success of a list evaluated at a particular generic. -/
def Outcome {L : Structure.{u}} (e₀ : M.Domain → L.Domain)
    (w Q E J x k : M.Domain) (A : M.Domain → Prop) (F : L.Domain) : Prop :=
  ∃ n p H l, M.mem n w ∧ A p ∧ M.mem H Q ∧ M.mem l w ∧
    Trial M e₀ F n p H l ∧ ∀ q, A q → Window_d pairs E J x n k l H q

section
variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀) {X₀ F₀ : L.Domain}
include inj

/-- The index used by the continuation need not exceed n. If it is
smaller, the second window already covers the whole request. -/
theoremₛ join_windows (O : Cond_order_d M D V D) (table : Decisions_d M w D V T)
    (gen : Generic_d M D V D Ω)
    (fn : L.IsSetFunction (pairing z₀) F₀) (hp : M.mem p D) (hr : M.mem r D) (rp : ent r p V)
    (slots : ∀ k, M.mem k w → ∃ q, M.mem q D ∧ ent q r V ∧ (k = i → q = r) ∧
      Trial M e₀ F₀ k q T j ∧ Window_d pairs E J x n k j T q ∧
      ∀ u, M.mem u k → ∃ v, mark T u v q)
    (good : Outcome Z e₀ w Q E J x d Ω F₀) :
    Ω p ∧ ∀ q, Ω q → Window_d pairs E J x n d j T q := by
  obtain_dep ⟨k,q,H,l,hk,gq,_,_,win,tail⟩ := good
  obtain_dep ⟨a,ha,ar,_,trial,front,decide⟩ := slots k hk
  obtain ⟨rfl,rfl,rfl⟩ := trial_unique z₀ e₀ inj fn win trial
  refine ⟨gen.upward q p gq hp (O.trans q r p ha hr hp ar rp),?_⟩
  intro a ga c hc u hu un uc v markA
  by_cases uk : M.mem u k
  · obtain_dep ⟨s,gs,sq,sa⟩ := gen.directed q a gq ga
    have sd := (gen.proper s gs).1
    obtain_dep ⟨v',hv'⟩ := decide u uk
    have same := table.2.2.2 s sd u v v' (table.2.2.1 a (gen.proper a ga).1 s sd sa u v markA)
      (table.2.2.1 q ha s sd sq u v' hv')
    subst v'
    exact front c hc u uk un uc v hv'
  exact tail a ga c hc u hu uk uc v markA
end

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
