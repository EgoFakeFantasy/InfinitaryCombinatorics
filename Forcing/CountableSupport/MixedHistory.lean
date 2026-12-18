import MixedContinuation

/-! Transport the recursion decisions to their actual prefix rows by uniqueness of the terminal row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (M : Structure.{u}) in
/-- Execution at the actual row computed by the final iteration,
including coordinates for which the scheduled input was not a name. -/
set_predicate History_d / history_m (w b μ ν θ ρ ℓ c A R t K J π S F G) in M :=
  ⟪∀ i ∈ π, ∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
    ∃ N, Pick_d(S,i,R,N,t) ∧ Action_d(w,b,μ,ν,θ,ρ,ℓ,c,A,R,t,K,J,i,D,V,N)⟫

theoremₛ history (hw : M.IsOmega w)
    (params : Parameters_d M a w b μ ν θ ρ ℓ c A R t K J)
    (rec' : Record_d pairs recipe w b t P H B a π S)
    (it : Run pairs w b δ S F G) :
    History_d M w b μ ν θ ρ ℓ c A R t K J π S F G := by
  intro i hi D V hd hv
  obtain_dep ⟨x,ix⟩ := (rec'.1.2.2 i).mp hi
  obtain_dep ⟨U,rest,_,value⟩ := rec'.2.2 i hi x ix
  obtain_dep ⟨j,B',R',N,seq,term,tag',op⟩ := unpack Z params value
  have eq : i = j := by
    apply Z.1.eq_of_same_members
    intro l
    rw [seq.2.2 l]
    constructor
    · intro li
      obtain_dep ⟨v,lv⟩ := (rec'.1.2.2 l).mp (rec'.1.1.transitive i hi l li)
      exact ⟨v,(rest.2 l v).mpr ⟨li,lv⟩⟩
    exact fun ⟨v,lv⟩ => ((rest.2 l v).mp lv).1
  subst j
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw (limited_plan Z rec'.2.1 rest)
    (terminal_at Z hw rec'.2.1 it hd hv rest) term
  obtain_dep ⟨v,rx,nt⟩ := tag'
  exact ⟨N,⟨x,v,ix,rx,nt⟩,op⟩

theoremₛ history_free (sys : Row_system_d pairs δ F G b) (succ : M.SuccessorOf δ π)
    (hist : History_d M w b μ ν θ ρ ℓ c A R t K J π S F G)
    (hi : M.mem i π) (idle : Bookkeeping.Free_d M J i) : Pick_d M S i R K t := by
  have hj := (succ i).mpr (.inl hi)
  obtain_dep ⟨D,hd⟩ := (sys.conditions.2.2 i).mp hj
  obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 i).mp hj
  obtain_dep ⟨N,pick,act⟩ := hist i hi D V hd hv
  exact Action_d.free act idle ▸ pick

theoremₛ unique_size (plan : Book_d pairs b α μ ν π E N J g)
    (left : Ready_d M J i D ξ) (right : Ready_d M J i D η) : ξ = η := by
  obtain_dep ⟨r,task,_⟩ := left
  obtain_dep ⟨t,other,_⟩ := right
  exact (plan.1 i ξ r η t task other).1

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
