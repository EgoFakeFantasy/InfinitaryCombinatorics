import GuardrailBooks
import MatrixAdaptive
import GuardrailCarry

/-! Read the actual order name and its local certificate at each successor of an adaptive schedule. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Install_d / install_m (w b t P H B S x) in M using I₀,hE :=
  ⟪∃ i D V N W, Formula.satisfies_isSequenceOfLength_iff(S,i) ∧ Terminal_d(w,b,S,i,D,V) ∧
    Matrix.Triple_d(x,N,W,t) ∧ check_sat_l(b,P,N) ∧ Named_d(D,V,b,N,W,t) ∧
    chainCheck_sat_l(D,V,b,N,W) ∧
    ∀ h ∈ H, ∀ X K J, Pick_d(B,h,X,K,J) → Good_d(w,i,b,t,P,D,V,X,K,J,W)⟫

theoremₛ decision (step : Install_d pairs w b t P H B S x) : Decision_d pairs w b S x := by
  obtain_dep ⟨i,D,V,N,W,seq,term,key,_,named,cc,_⟩ := step
  exact ⟨i,D,V,N,W,t,seq,term,key,named,cc⟩

theoremₛ scheduled_steps {test : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (s₀ : Schedule pairs w b α S test)
    (pass : ∀ U x, test U x → Install_d pairs w b t P H B U x)
    (succ : M.SuccessorOf β α) (it : Run pairs w b β S F G)
    (hh : M.mem h H) (pick : Pick_d M B h X K J) :
    Steps_d pairs w b t P X K J β F G := by
  intro j hj i sj D V D' V' hd hv hd' hv'
  have hi : M.mem i α := by
    rcases (succ j).mp hj with ja | eq
    · exact s₀.seq.1.transitive j ja i sj.predecessor_mem
    exact (eq i).mp sj.predecessor_mem
  obtain_dep ⟨U,x,N,W,r,rest,_,tag,ok,named,next⟩ :=
    actual_step Z hw s₀ it hi sj hd hv hd' hv'
  obtain_dep ⟨l,C,R,N',Q',seq,term,key,check,_,_,good⟩ := pass U x ok
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique key tag
  have eq : l = i := by
    apply Z.1.eq_of_same_members
    intro k
    rw [seq.2.2 k]
    refine ⟨fun ⟨z,kz⟩ => ((rest.2 k z).mp kz).1,?_⟩
    intro ki
    obtain_dep ⟨z,kz⟩ := (s₀.seq.2.2 k).mp (s₀.seq.1.transitive i hi k ki)
    exact ⟨z,(rest.2 k z).mpr ⟨ki,kz⟩⟩
  subst l
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw (limited_plan Z s₀.plan rest) term
    (terminal_at Z hw s₀.plan it hd hv rest)
  exact ⟨_,_,check,named,next,good h hh X K J pick⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
