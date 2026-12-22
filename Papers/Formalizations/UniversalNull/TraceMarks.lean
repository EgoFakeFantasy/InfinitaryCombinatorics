import Formalizations.UniversalNull.TraceTickets

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput

section
variable (J₀ : kpair_convention_l.Interpretation M)

/-- u is the truncation at the lower side of the new cut. It reads
both the original code on d and the point on v. -/
set_predicate JointCut_d / jointCut_m (w a T D R S d e H W v) in M using J₀ :=
  ⟪∀ f ∈ D, entry_sat_l(f,e,S) → entry_sat_l(f,v,S) →
    ∃ u ∈ D, entry_sat_l(f,u,S) ∧ entry_sat_l(u,d,S) ∧ entry_sat_l(u,v,S) ∧
      ∀ α ∈ a, ∃ C, earns_sat_l(w,T,d,e,R,H,W,α,C) ∧ fast_sat_l(w,f,e,u,R,C)⟫

set_predicate TraceMarks_d / traceMarks_m (w a k T D R S) in M using J₀ :=
  ⟪∀ K, K ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(K,k) →
    ∀ d ∈ D, ∀ H, ∀ t ∈ D, entry_sat_l(t,d,S) →
      ∃ e ∈ D, entry_sat_l(e,t,S) ∧ ∃ W, paid_sat_l(w,T,e,R,W) ∧
        ∀ v ∈ K, JointCut_d(w,a,T,D,R,S,d,e,H,W,v)⟫
end

include prep gen in
theoremₛ find_trace_mark (marks : TraceMarks_d pairs w a k T D R S)
    (sub : M.MemberSubset K D) (small : card K k)
    (hd : M.mem d D) (hit : ∃ p, M.mem p d ∧ Ω p) (H : M.Domain) :
    ∃ e W, M.mem e D ∧ ent e d S ∧ (∃ q, M.mem q e ∧ Ω q) ∧
      Paid_d pairs w T e R W ∧ ∀ v, M.mem v K → JointCut_d pairs w a T D R S d e H W v := by
  obtain_dep ⟨p,hp,gp⟩ := hit
  obtainₛ E,cut := ⟪q ∈ B | ∃ e ∈ D, q ∈ e ∧ entry_sat_l(e,d,S) ∧ ∃ W,
    paid_sat_l(w,T,e,R,W) ∧ ∀ v ∈ K, jointCut_sat_l(w,a,T,D,R,S,d,e,H,W,v)⟫ using pairs
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp E (by
    intro r hr
    obtain_dep ⟨t,ht,rt⟩ := prep.sys.located r hr.1 hr.2.1
    have td := prep.sys.drop t d ht hd r p rt hp hr.2.2
    obtain_dep ⟨e,he,et,W,paid,joint⟩ := marks K sub small d hd H t ht td
    obtain_dep ⟨y,hy,yr⟩ := prep.sys.lift e t he ht et r rt
    have pos := prep.sys.inside e he y hy
    exact ⟨y,⟨pos.1,pos.2,yr⟩,(cut y).mpr ⟨pos.1,e,he,hy,
      prep.sys.trans e t d he ht hd et td,W,paid,joint⟩⟩)
  obtain_dep ⟨_,e,he,qe,ed,W,paid,joint⟩ := (cut q).mp hq
  exact ⟨e,W,he,ed,⟨q,qe,gq⟩,paid,joint⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
