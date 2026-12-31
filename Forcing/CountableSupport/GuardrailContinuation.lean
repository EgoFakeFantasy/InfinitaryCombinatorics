import GuardrailRecord
import GuardrailLedger

/-! The successor rule is needed only on the prefixes that already implement the same specification. -/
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
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) (ψ₀ : BinarySchema 1)
set_predicate Current_d / current_m (w b t P H B a i S j F G D V L) in M using I₀,hE,ψ₀ :=
  ⟪Record_d(w,b,t,P,H,B,a,i,S) ∧ Formula.satisfies_isSuccessor_iff(j,i) ∧
    run_sat_l(w,b,j,S,F,G) ∧ entry_sat_l(i,D,F) ∧ entry_sat_l(i,V,G) ∧
    AllCCC_d(w,F,G) ∧ Display_d(w,b,t,P,D,V) ∧ Ledger_d(w,i,b,t,P,D,V,H,B,L) ∧
    ∀ h ∈ H, ∀ X R U, Pick_d(L,h,X,R,U) → Requests_d(w,D,V,X,R,U)⟫

set_predicate Continue_d / continue_m (w b t P H B a γ) in M using I₀,hE,ψ₀ :=
  ⟪∀ i ∈ γ, ∀ S j F G D V L, Current_d(w,b,t,P,H,B,a,i,S,j,F,G,D,V,L) →
    ∃ x, Judgment_d(w,b,t,P,H,B,a,S,x)⟫

set_predicate Constructed_d / constructed_m (w b t P H B a γ δ E T Q S F G) in M using I₀,hE,ψ₀ :=
  ⟪Record_d(w,b,t,P,H,B,a,γ,S) ∧ run_sat_l(w,b,δ,S,F,G) ∧
    Loaded_d(δ,b,S,F,G) ∧ Matrix.Chain_d(δ,b,S,F,G) ∧ AllCCC_d(w,F,G) ∧
    Guardrail.Along_d(w,b,t,P,E,H,T,Q,δ,F,G)⟫
end

theoremₛ finish {ψ₀ : BinarySchema 1} (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b)
    (og : ord γ) (succ : M.SuccessorOf δ γ)
    (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (local' : Continue_d pairs ψ₀ w b t P H B a γ) :
    ∃ S F G, Constructed_d pairs ψ₀ w b t P H B a γ δ E T Q S F G := by
  obtain_dep ⟨S,rec'⟩ := run_record Z (ψ₀ := ψ₀) (t := t) (P := P) (H := H) (B := B) (a := a)
    hw empty og (by
      intro i hi S rec' j F G D V sj it hd hv cc
      have sc := (record_iff Z).mp rec'
      have sub : M.MemberSubset j δ := by
        intro l hl
        rcases (sj l).mp hl with li | eq
        · exact (succ l).mpr (.inl (og.transitive i hi l li))
        exact (Z.1.eq_of_same_members l i eq).symm ▸ (succ i).mpr (.inl hi)
      obtain_dep ⟨L,debts⟩ := ledger Z fixed₀ i t D V
      obtain_dep ⟨h,hh⟩ := inhabited Z fixed₀.1
      obtain_dep ⟨_,_,_,pick,_⟩ := fixed₀.2.2.2.2.2 h hh
      have pass U x (ok : Judgment_d pairs ψ₀ w b t P H B a U x) := ok.1
      have disp := (scheduled_prefix Z hw fixed₀ sc pass sj sub it hd hv hh pick).2
      exact local' i hi S j F G D V L ⟨rec',sj,it,hd,hv,cc,disp,debts,fun _ hh _ _ _ pick =>
        scheduled_requests Z hw fixed₀ sc pass sj sub it hd hv debts hh pick⟩)
  have sc := (record_iff Z).mp rec'
  obtain_dep ⟨F,G,it,_⟩ := build Z hw empty (KP.successor_isOrdinal kp og succ) sc.plan
  obtain ⟨exec,chain,cc⟩ := Schedule.executes Z hw sc it
  exact ⟨S,F,G,rec',it,exec,chain,cc,
    scheduled_along Z hw fixed₀ sc (fun _ _ ok => ok.1) succ it⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
