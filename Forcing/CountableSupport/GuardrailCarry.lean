import GuardrailBounded
import GuardrailSuccessor

/-! Carry realized trials and the finite intersection property through successor rows. -/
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

/-- Extend one chosen trial to a later column while preserving
the original condition and the very same trial index. -/
set_predicate Carry_d / carry_m (w b t P X J F G α D V) in M using I₀ :=
  ⟪∀ i ∈ α, ∀ B R, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
    ∀ A, A ⊆ X → finite_sat_l(w,A) → ∀ k ∈ w, ∀ p ∈ B,
    Realized_d(i,b,t,P,B,R,J,A,k,p) →
    ∃ q ∈ D, entry_sat_l(q,p,V) ∧ Realized_d(α,b,t,P,D,V,J,A,k,q)⟫

set_predicate Maintained_d / maintained_m (w b t P X K J F G α) in M using I₀ :=
  ⟪∀ D V, entry_sat_l(α,D,F) → entry_sat_l(α,V,G) →
    Seated_d(α,b,t,P,D) ∧ Carry_d(w,b,t,P,X,J,F,G,α,D,V) ∧ Fair_d(w,α,b,t,P,D,V,X,K,J)⟫

set_predicate Steps_d / steps_m (w b t P X K J δ F G) in M using I₀ :=
  ⟪∀ j ∈ δ, ∀ i, Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ D V B R, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
      entry_sat_l(j,B,F) → entry_sat_l(j,R,G) →
      ∃ N W, check_sat_l(b,P,N) ∧ Named_d(D,V,b,N,W,t) ∧
        row_next_sat_l(i,D,V,b,N,W,t,B,R) ∧ Good_d(w,i,b,t,P,D,V,X,K,J,W)⟫
end

theoremₛ initial (sys : Row_system_d pairs δ F G b) (hw : M.IsOmega w)
    (nil : ∀ x, ¬ M.mem x i) : Maintained_d pairs w b t P X K J F G i := by
  intro D V hd hv
  refine ⟨fun x hx => (nil x hx).elim,fun x hx => (nil x hx).elim,?_⟩
  intro A _ _ p hp _ n hn
  obtain_dep ⟨k,hk,nk,_⟩ := above_two Z hw hn hn
  exact ⟨k,hk,nk,p,hp,(sys.stages _ _ _ hd hv).order.refl _ hp,
    fun _ _ _ _ x hx => (nil x hx).elim⟩

theoremₛ successor (sys : Row_system_d pairs δ F G b) (steps : Steps_d pairs w b t P X K J δ F G)
    (hj : M.mem j δ) (s : M.SuccessorOf j i)
    (ih : Maintained_d pairs w b t P X K J F G i) :
    Maintained_d pairs w b t P X K J F G j := by
  intro B R hb hr
  obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z sys hb s.predecessor_mem
  obtain_dep ⟨N,W,ca,named,next,good⟩ := steps j hj i s D V B R hd hv hb hr
  have lo := sys.stages _ _ _ hd hv
  have hi := sys.stages _ _ _ hb hr
  have link := sys.links i j D V B R hd hv hb hr (fun x hx => (s x).mpr (Or.inl hx))
  obtain ⟨seat,carry,_⟩ := ih D V hd hv
  have ext : Extension pairs i j b t P D V B R W :=
    ⟨s,lo,hi,link,seat,N,ca,named,next⟩
  refine ⟨?_,?_,ext.fair Z good⟩
  · intro l hl z hz
    rcases (s l).mp hl with li | eq
    · obtain_dep ⟨u,hu,tag⟩ := seat l li z hz
      exact ⟨u,link.mem _ hu,tag⟩
    have e := Z.1.eq_of_same_members l i eq
    subst l
    exact slot Z lo ca next lo.base hz
  intro l hl U S hu hs A ax fa k hk p hp trial
  rcases (s l).mp hl with li | eq
  · obtain_dep ⟨q,hq,qp,hit⟩ := carry l li U S hu hs A ax fa k hk p hp trial
    obtain_dep ⟨r,hp',rq,all⟩ := ext.slide Z good ax fa hk hq hit
    have pd := (sys.links l i U S D V hu hs hd hv
      (((sys.conditions.1.mem hj).mem s.predecessor_mem).transitive.memberSubset li)).mem p hp
    exact ⟨r,hp',hi.order.trans _ _ _ hp' (link.mem _ hq) (link.mem _ pd) rq
      ((link.order _ _ hq pd).mpr qp),all⟩
  have e := Z.1.eq_of_same_members l i eq
  subst l
  have eu := sys.conditions.2.1.2 i U D hu hd
  have es := sys.relations.2.1.2 i S V hs hv
  subst U S
  exact ext.slide Z good ax fa hk hp trial

end Guardrail
end InfinitaryCombinatorics.CountableSupport
