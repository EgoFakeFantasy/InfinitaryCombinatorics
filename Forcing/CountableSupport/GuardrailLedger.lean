import GuardrailHistory

/-! Produce one set of all active requirements for the next stage, before taking the generic. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Account_d / account_m (w i b t P D V B h v) in M using I₀ :=
  ⟪∃ X K J I L T, Pick_d(B,h,X,K,J) ∧ Matrix.Triple_d(v,X,L,T) ∧
    Formula.satisfies_isCartesianProduct_iff(I,X,w) ∧
    Stamp_d(i,b,t,P,D,V,K,X,L) ∧ Stamp_d(i,b,t,P,D,V,J,I,T)⟫

/-- The current prefix, with separate tables for activated limits
and trial hits. No generic has been selected. -/
set_predicate Ledger_d / ledger_m (w i b t P D V H B L) in M using I₀ :=
  ⟪Plan_d(L) ∧ ∀ h ∈ H, ∃ X K J I R S, Pick_d(B,h,X,K,J) ∧ Pick_d(L,h,X,R,S) ∧
    Formula.satisfies_isCartesianProduct_iff(I,X,w) ∧
    Stamp_d(i,b,t,P,D,V,K,X,R) ∧ Stamp_d(i,b,t,P,D,V,J,I,S)⟫
end

theoremₛ ledger (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B) (i t D V : M.Domain) :
    ∃ L, Ledger_d pairs w i b t P D V H B L := by
  let ρ := ((((((((Definable.nilEnv w).push w).push i).push b).push t).push P).push D).push V).push B
  let φ : BinarySchema 8 := {
    code := closedₛ account_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel h v : φ.denote ρ h v ↔ Account_d pairs w i b t P D V B h v :=
    readₛ account_sat_l pairs Z.1 ((ρ.push h).push v)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,L,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ H (by
    intro h hh
    obtain_dep ⟨X,K,J,pick,_⟩ := fixed₀.2.2.2.2.2 h hh
    obtainₛ I,box := ⟪X × w⟫ using pairs
    obtain_dep ⟨R,left⟩ := stamp Z i b t P D V K X
    obtain_dep ⟨S,right⟩ := stamp Z i b t P D V J I
    obtain_dep ⟨v,key⟩ := triple Z X R S
    exact ⟨v,(rel h v).mpr ⟨X,K,J,I,R,S,pick,key,box,left,right⟩⟩)
  refine ⟨L,⟨?_,fn.1.2⟩,?_⟩
  · intro a ha
    obtain_dep ⟨h,v,key⟩ := fn.1.1 a ha
    obtain_dep ⟨X,_,_,_,R,S,_,⟨u,vx,tag⟩,_⟩ := (rel h v).mp (law h v ⟨a,key,ha⟩)
    exact ⟨h,v,X,u,R,S,key,vx,tag⟩
  intro h hh
  obtain_dep ⟨v,_,hv⟩ := fn.2.2 h hh
  obtain_dep ⟨X,K,J,I,R,S,pick,⟨u,vx,tag⟩,ok⟩ := (rel h v).mp (law h v hv)
  exact ⟨X,K,J,I,R,S,pick,⟨v,u,hv,vx,tag⟩,ok⟩

variable {test : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (s₀ : Schedule pairs w b α S test) (pass : ∀ U x, test U x → Install_d pairs w b t P H B U x)
include hw fixed₀ s₀ pass

theoremₛ scheduled_requests (succ : M.SuccessorOf β α) (incl : M.MemberSubset β δ)
    (it : Run pairs w b β S F G) (hd : ent α D F) (hv : ent α V G)
    (debts : Ledger_d pairs w α b t P D V H B L)
    (hh : M.mem h H) (pick : Pick_d M L h X R U) : Requests_d pairs w D V X R U := by
  obtain_dep ⟨X',K,J,I,R',U',ticket,other,box,left,right⟩ := debts.2 h hh
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique debts.1 pick other
  have fair := (scheduled_prefix Z hw fixed₀ s₀ pass succ incl it hd hv hh ticket).1
  exact (requests_iff Z (it.1.stages _ _ _ hd hv).order box left right).mpr fair

end Guardrail
end InfinitaryCombinatorics.CountableSupport
