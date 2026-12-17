import Presentation
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.Tactic.Witness.Standard

/-! Turn a definable forcing in the language of membership into
an actual iteration. The Boolean flag is the internal support policy,
false for finite support and true for countable support. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

open Logic.FirstOrder in
theorem extensionality : YesMetaZFC.SetTheory.Definitional.Project.Derives ZFC Axioms.extensionality := by
  have ax : fo_theory ZFC (fo_sentence Axioms.extensionality) :=
    ⟨_, .zf .extensionality, rfl⟩
  unfold YesMetaZFC.SetTheory.Definitional.Project.Derives
  simpa [Logic.FirstOrder.Formula.fromSentence, Renaming.emptyFree] using
    (Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) ax)

/-- Only closed ground sentences are reflected. We do not transfer a
generic filter or an extension along an elementary substructure. -/
theorem derive_on_countable_grounds {s : Sentence}
    (proof : ∀ N : Structure.{0}, N.Models ZFC → ∀ e : Nat → N.Domain, Function.Surjective e →
      ∀ η : Env N 0, Formula.satisfies η s.formula) : Derives ZFC s := by
  apply FirstOrderSemantics.complete_l extensionality
  intro G z
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain_dep ⟨N, _, theory, η, agree, enum, onto⟩ :=
    FirstOrderSemantics.countable_env_l G z.1 (⟨Fin.elim0, f⟩ : Env G 0)
  exact (agree s.formula s.freeClosed).mpr (proof N ((theory ZFC).mpr z) enum onto η)

end Values

namespace Definable
variable (φ : UnarySchema 2) (countable : Bool)

/-- Only construction of a generic asks for an external enumeration.
The extension is the actual quotient attached to the terminal row. -/
theoremₛ supported_model (spec : Ordered.{u} φ) {γ} (ord : M.IsOrdinal γ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ ω δ b F G D V U, M.IsOmega ω ∧ M.SuccessorOf δ γ ∧
      Row_iteration_d pairs countable ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Row_stage_d M γ D V b ∧
      Generic_d M D V D U ∧ (extension_l M zf D V D U).Models ZFC := by
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain_dep ⟨δ, b, F, G, D, V, next, it, hd, hv, st⟩ := supported Z φ countable spec hw ord
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ st.base))
  exact ⟨ω, δ, b, F, G, D, V, U, hw, next, it, hd, hv, st, gen, preserves_zfc_l st.order Z gen⟩

/- The formula explicitly asks for the history *and* the terminal
forcing. In particular it does not quantify over empty collections of
candidate histories in the antecedent of a forcing assertion. -/
variable (hE : Extensional M) (H : BinarySchema 3) in
set_predicate HasRows_d / hasRows_m () bound in M using hE, H :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) → ∃ ω δ b F G D V,
    Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isSuccessor_iff(δ, γ) ∧
    binary_pred_anchor_l(rowₛ[δ,b,ω], F, G, ω) ∧ entry_sat_l(γ, D, F) ∧
    entry_sat_l(γ, V, G) ∧ row_stage_sat_l(γ, D, V, b)⟫

noncomputable def history : BinarySchema 3 :=
  row_iteration_s (successor (nameSchema φ)) countable

noncomputable def hasRows : Sentence :=
  ⟨hasRows_m (history φ countable), hasRows_m_freeClosed _⟩

theoremₛ history_iff (ω δ b F G : M.Domain) :
    (history φ countable).denote
      (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)),
        fun _ => ω⟩ : Env M 3) F G ↔
      Row_iteration_d pairs countable ω b (successor (nameSchema φ)) (nilEnv ω) δ F G := by
  have eq : (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons ω Fin.elim0)),
      fun _ => ω⟩ : Env M 3) = (row_op_env_l (nilEnv ω) ω b).push δ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [eq]
  exact row_iteration_denote_l pairs Z.1 _ _ _ _ _ _ _ _

include Z in
theoremₛ realizes (spec : Ordered.{u} φ) : M.SatisfiesSentence (hasRows φ countable) := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (hasRows_sat_l Z.1 (history φ countable) (⟨Fin.elim0, f⟩ : Env M 0)).mpr
  intro γ ord
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain_dep ⟨δ, b, F, G, D, V, next, it, hd, hv, st⟩ := supported Z φ countable spec hw ord
  refine ⟨ω, δ, b, F, G, D, V, hw, next, ?_, hd, hv, st⟩
  exact (history_iff Z φ countable ω δ b F G).mpr it

theoremₛ derives_rows (spec : Ordered.{0} φ) : Derives ZFC (hasRows φ countable) :=
  FirstOrderSemantics.complete_l Values.extensionality (fun _ nz => realizes nz φ countable spec)

end Definable
end InfinitaryCombinatorics.CountableSupport
