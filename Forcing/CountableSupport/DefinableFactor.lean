import CanonicalNames
import YesMetaZFC.Tactic.Witness.Standard
import CountableSupport

/-! Discharge the one-step obligation from a semantic ZFC proof about
a definable poset. In particular, the user need not write or manipulate
forcing names for any of the three components. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Definable

variable (φ : UnarySchema 2)

/-- A definable preorder can be iterated before proving any preservation theorem. -/
structure Ordered extends Defines.{u} φ where
  valid : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 3,
    Formula.satisfies η φ.code.erase →
      Preord_d N (η.bound 1) (η.bound 2) ∧ Top_d (M := N) (η.bound 1) (η.bound 2) (η.bound 0)

/-- In each ZFC model the two projected components define a proper
preorder and the final component names a greatest element. -/
structure IsProper extends Ordered.{u} φ where
  proper : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
    Formula.satisfies η (carrier φ).code.erase →
      Proper_exists_d (kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C))))
        (η.bound 0) (η.bound 1)

include Z in
private theorem consequence {B R b} (O : Cond_order_d M B R B)
    (hb : M.mem b B) {m} (source target : Formula 1 m)
    (hs : source.FreeClosed) (ht : target.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N m,
      Formula.satisfies η source → Formula.satisfies η target)
    (env : Env M m) (ok : ∀ v : Term m, Name_d M B (v.eval env))
    (h : Forces_d M B R B source env b) : Forces_d M B R B target env b := by
  have nz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) B (eq ▸ hb)
  have closed : (Definitional.Formula.imp source target).FreeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨hs, ht⟩
  apply forces_mp_l Z.1 (forces_regular_l O zf source env ok).1
    (forces_regular_l O zf target env ok) hb nz _ h
  exact forces_valid_l O Z _ closed
    (fun N hN η => (Formula.satisfies_imp_iff _ _ _).mpr (valid N hN η))
    env (fun i => ok (.bound i)) hb nz

include Z in
theorem ordered_factor (spec : Ordered.{u} φ) (ρ : Env M 0) : OrderedFactor (nameSchema φ) ρ := by
  intro α B R b stage
  obtain_dep ⟨A, T, t, raw, uniq⟩ := canonical Z φ spec.toDefines ρ stage.order b
  obtain_dep ⟨nt, na, nh, _, _, _, _, fa, fh⟩ := (decode Z φ ρ B R b A T t).mp raw
  have nz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) B (eq ▸ stage.base)
  have ordNames : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound i => exact Fin.cases na (fun _ => nt) i
  have topNames : ∀ v : Term 3, Name_d M B (v.eval (top_env_l A T t)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound i => exact Fin.cases nh (fun j => ordNames (.bound j)) i
  have hc := (forces_env_l (B := B) (R := R) (z := B) Z.1
    (carrier φ).code.erase (carrier φ).code.closed (((nilEnv B).push T).push A)
    (ord_env_l M A T) (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) b).mp (fa b stage.base nz)
  have full := (forces_env_l (B := B) (R := R) (z := B) Z.1 φ.code.erase φ.code.closed
    ((((nilEnv B).push T).push A).push t) (top_env_l A T t)
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) b).mp (fh b stage.base nz)
  have order (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2)
      (h : Formula.satisfies η (carrier φ).code.erase) : Preord_d N (η.bound 0) (η.bound 1) := by
    obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff η φ.code.erase).mp h
    exact (spec.valid N C (η.push x) hx).1
  refine ⟨A, T, t, raw, na, nt, nh, ?_, ?_, uniq⟩
  · exact consequence Z stage.order stage.base _ _ (carrier φ).code.closed
      (preord_m_freeClosed _ _ rfl rfl)
      (fun N hN η h => (preord_sat_l hN.1 η .newest (.bound 1)).mpr (order N hN η h))
      _ ordNames hc
  · exact consequence Z stage.order stage.base _ _ φ.code.closed
      (top_m_freeClosed _ _ _ rfl rfl rfl)
      (fun N hN η h => (top_sat_l hN.1 η (.bound 1) (.bound 2) .newest).mpr ((spec.valid N hN η h).2))
      _ topNames full

theoremₛ supported (countable : Bool) (spec : Ordered.{u} φ) {ω γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs countable ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Row_stage_d M γ D V b := by
  obtainₛ δ, next := ⟪succₛ(γ)⟫
  obtainₛ b, empty := ⟪∅[M]⟫
  have rule := order_rule_for Z countable hw (ordered_factor Z φ spec (nilEnv ω))
  obtain_dep ⟨F, G, it⟩ := row_iteration_l zf hw empty rule (KP.successor_isOrdinal (ZF.modelsKP zf) ord next)
  obtain_dep ⟨D, hd⟩ := (it.1.conditions.2.2 γ).mp next.predecessor_mem
  obtain_dep ⟨V, hv⟩ := (it.1.relations.2.2 γ).mp next.predecessor_mem
  exact ⟨δ, b, F, G, D, V, next, it, hd, hv, it.1.stages γ D V hd hv⟩

/-- Include the final row explicitly. No cofinality condition or
properness assumption enters the construction. -/
theorem build (spec : Ordered.{u} φ) {ω γ} (hw : M.IsOmega ω) (ord : M.IsOrdinal γ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G := by
  obtain_dep ⟨δ, b, F, G, D, V, next, it, hd, hv, _⟩ := supported Z φ true spec hw ord
  exact ⟨δ, b, F, G, D, V, next, it, hd, hv⟩

include Z in
/-- Transfer any ZFC-valid property of the carrier and ordering to the
canonical names at a successor stage. -/
theorem forces_carrier (ρ : Env M 0) {α B R b A T t} (stage : Row_stage_d M α B R b)
    (raw : names (nameSchema φ) ρ B R b A T t) (target : Formula 1 2) (ht : target.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 2,
      Formula.satisfies η (carrier φ).code.erase → Formula.satisfies η target) :
    Forces_d M B R B target (ord_env_l M A T) b := by
  obtain_dep ⟨nt, na, _, _, _, _, _, fa, _⟩ := (decode Z φ ρ B R b A T t).mp raw
  have nz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) B (eq ▸ stage.base)
  have ordNames : ∀ v : Term 2, Name_d M B (v.eval (ord_env_l M A T)) := by
    intro v
    cases v with
    | free _ => exact nt
    | bound i => exact Fin.cases na (fun _ => nt) i
  have hc := (forces_env_l (B := B) (R := R) (z := B) Z.1
    (carrier φ).code.erase (carrier φ).code.closed (((nilEnv B).push T).push A)
    (ord_env_l M A T) (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) b).mp (fa b stage.base nz)
  exact consequence Z stage.order stage.base _ _ (carrier φ).code.closed ht valid _ ordNames hc

include Z in
/-- From an ordinary definition and proof of properness to the canonical
successor factor over every earlier forcing in the internal iteration. -/
theorem factor (spec : IsProper.{u} φ) (ρ : Env M 0) : ProperFactor (nameSchema φ) ρ := by
  intro α B R b stage
  obtain_dep ⟨A, T, t, raw, na, nt, nh, ord, top, uniq⟩ := ordered_factor Z φ spec.toOrdered ρ α B R b stage
  refine ⟨A, T, t, raw, na, nt, nh, ord, top, ?_, uniq⟩
  exact forces_carrier Z φ ρ stage raw _
      (proper_exists_m_freeClosed _ _ rfl rfl)
      (fun N hN η h => (proper_exists_sat_l
        (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hN))))
          hN.1 η .newest (.bound 1)).mpr (spec.proper N hN η h))

/-- A countable ground, an internal length of uncountable cofinality,
and the ordinary definable poset suffice for the final extension. -/
theorem model (spec : IsProper.{u} φ) {ω γ cf} (hw : M.IsOmega ω)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ δ b F G D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (nameSchema φ)) (nilEnv ω) δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Proper_d pairs ω D V D ∧
      Generic_d M D V D U ∧ Reads Z ω γ F G b D V U :=
  extension Z hw hc large (factor Z φ spec (nilEnv ω)) enum onto

end Definable

end InfinitaryCombinatorics.CountableSupport
