import GuardrailSchedule

/-! Expose adaptive schedules in the object language. The extra binary schema may examine the entire earlier plan. -/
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

set_predicate Judgment_d / judgment_m (w b t P H B a S x) in M using I₀,hE,ψ₀ :=
  ⟪Install_d(w,b,t,P,H,B,S,x) ∧ Submatrix.FormulaAt_d(a,S,x)⟫

set_predicate Record_d / record_m (w b t P H B a α S) in M using I₀,hE,ψ₀ :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(S,α) ∧ Plan_d(S) ∧
    ∀ i ∈ α, ∀ x, entry_sat_l(i,x,S) → ∃ U, Formula.satisfies_isRestriction_iff(U,S,i) ∧
      Judgment_d(w,b,t,P,H,B,a,U,x)⟫
end

theoremₛ record_iff {ψ₀ : BinarySchema 1} :
    Record_d pairs ψ₀ w b t P H B a α S ↔
      Schedule pairs w b α S (Judgment_d pairs ψ₀ w b t P H B a) := by
  constructor
  · rintro ⟨seq,plan,log⟩
    refine ⟨seq,plan,fun i hi x ix => ?_⟩
    obtain_dep ⟨U,cut,ok⟩ := log i hi x ix
    exact ⟨U,cut,decision Z ok.1,ok⟩
  intro h
  refine ⟨h.seq,h.plan,fun i hi x ix => ?_⟩
  obtain_dep ⟨U,cut,_,ok⟩ := h.trace i hi x ix
  exact ⟨U,cut,ok⟩

theoremₛ run_record (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (oγ : ord γ)
    {ψ₀ : BinarySchema 1}
    (step : ∀ i, M.mem i γ → ∀ S, Record_d pairs ψ₀ w b t P H B a i S →
      ∀ j F G D V, M.SuccessorOf j i → Run pairs w b j S F G →
        ent i D F → ent i V G → AllCCC_d pairs w F G →
          ∃ x, Judgment_d pairs ψ₀ w b t P H B a S x) :
    ∃ S, Record_d pairs ψ₀ w b t P H B a γ S := by
  let ρ := (((((((Definable.nilEnv w).push w).push b).push t).push P).push H).push B).push a
  let φ : BinarySchema 7 := {
    code := closedₛ judgment_m ψ₀ (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel S x : φ.denote ρ S x ↔ Judgment_d pairs ψ₀ w b t P H B a S x :=
    readₛ judgment_sat_l pairs Z.1 ψ₀ ((ρ.push S).push x)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨S,sc⟩ := adaptive Z hw empty oγ φ ρ rel (fun _ _ ok => decision Z ok.1)
    (fun i hi S sch => step i hi S ((record_iff Z).mpr sch))
  exact ⟨S,(record_iff Z).mpr sc⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
