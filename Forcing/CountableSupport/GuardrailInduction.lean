import GuardrailLimit

/-! Guardrail induction along arbitrary internal finite-support iterations. -/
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
theoremₛ maintain (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F)
    (thin' : Thin_d pairs w δ X J) (steps : Steps_d pairs w b t P X K J δ F G)
    (ha : M.mem α δ) : Maintained_d pairs w b t P X K J F G α := by
  let ρ := (((((((((Definable.nilEnv w).push w).push b).push t).push P).push X).push K).push J).push F).push G
  let φ : UnarySchema 9 := {
    code := closedₛ maintained_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ Maintained_d pairs w b t P X K J F G i :=
    readₛ maintained_sat_l pairs Z.1 (ρ.push i) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel α).mp
  apply (sys.conditions.1.mem ha).inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ α
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi le ih
  have id' : M.mem i δ := le.elim (fun eq => eq.symm ▸ ha)
    (fun h => sys.conditions.1.transitive α ha i h)
  apply (rel i).mpr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · exact initial Z sys hw nil
  · exact successor Z sys steps id' succ ((rel j).mp (ih j succ.predecessor_mem))
  exact at_limit Z hw sys lim id' thin' (fun j hj => (rel j).mp (ih j hj)) fs

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Maintenance_d / maintenance_m () in M using I₀ :=
  ⟪∀ w b t P X K J δ F G, Formula.satisfies_isOmega_iff(w) → row_system_sat_l(δ,F,G,b) →
    row_system_supp_sat_l[false] (w,F) → Thin_d(w,δ,X,J) → Steps_d(w,b,t,P,X,K,J,δ,F,G) →
    ∀ i ∈ δ, Maintained_d(w,b,t,P,X,K,J,F,G,i)⟫

noncomputable def maintenance : Sentence := ⟨maintenance_m,maintenance_m_freeClosed⟩

theoremₛ derives_maintenance : Derives ZFC maintenance := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  exact (maintenance_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ _ _ _ _ _ _ hw sys fs thin' steps _ hi =>
    maintain C hw sys fs thin' steps hi

end Guardrail
end InfinitaryCombinatorics.CountableSupport
