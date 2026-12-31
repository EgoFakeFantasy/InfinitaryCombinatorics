import SplitMaster
import RequestRecursion

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable (hE : Extensional M) {n : Nat} (φ : Formula 1 (n+3)) in
set_predicate SplitState_d / splitState_m (ρ:assign[n] B R b V N p w x y) in M using hE :=
  ⟪∃ s τ μ W η, kpair_sat_l(y, s, τ) ∧ ng_name_sat_l(B, N, μ) ∧
    force_at_sat_l[φ] (consₛ(μ, consₛ(x, consₛ(w, ρ))), B, R, B, s) ∧
    (∀ r ∈ W, entry_sat_l(r, p, V)) ∧ check_sat_l(b, W, η) ∧ mem_force_sat_l(B, R, B, s, τ, η)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n : Nat}
    (φ : Formula 1 (n+3)) in
set_predicate SplitThread_d / splitThread_m (ρ:assign[n] F T b D V N A p w x i y) in M using I, hE, φ :=
  ⟪∃ α B R, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, T) ∧
    row_pr_state_sat_l(α, B, R, b, D, N, y) ∧ SplitState_d(ρ, B, R, b, V, N, p, w, x, y)⟫

variable {ω α B R b w X x N s τ y V p : M.Domain}

theorem split_state_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (hs : M.mem s B) (code : KPair_d M y s τ)
    (cw : Check_d M b ω w) (cx : Check_d M b X x) (ρ : Env M 0) :
    SplitState_d (M := M) (n := 0) splitFormula ρ B R b V N p w x y ↔
      SplitMaster Z ω b B R N X s ∧ ∃ W η, (∀ r, M.mem r W → Entry_d M r p V) ∧
        Check_d M b W η ∧ Mem_force_d M B R B s τ η := by
  rw [split_master_iff Z enum onto row hs cw cx]
  constructor
  · rintro ⟨m, σ, μ, W, η, key, nh, forced, sub, check, mem⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M code key
    exact ⟨⟨μ, nh, (forces_env_l Z.1 splitFormula split_closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) s).mp forced⟩,
      W, η, sub, check, mem⟩
  rintro ⟨⟨μ, nh, forced⟩, W, η, sub, check, mem⟩
  exact ⟨s, τ, μ, W, η, code, nh, (forces_env_l Z.1 splitFormula split_closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) s).mpr forced,
    sub, check, mem⟩

noncomputable def splitInvariant : BinarySchema (3+8) := {
  code := closedₛ[splitThread_m_freeClosed (n := 0) splitFormula _ _ _ _ _ _ _ _ _ _ _ _ _
    split_closed (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    splitThread_m (n := 0) splitFormula (Surface.sp_nil_m 13)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest }

theorem invariant_law (F T b D V N A E p w x i y : M.Domain) :
    splitInvariant.denote (requestEnv ((((Definable.nilEnv b).push x).push w).push p)
      F T b D V N A E) i y ↔
      SplitThread_d (n := 0) pairs splitFormula (Definable.nilEnv b) F T b D V N A p w x i y := by
  unfold splitInvariant
  simp only [schema_eval]
  let η := ((requestEnv ((((Definable.nilEnv b).push x).push w).push p)
    F T b D V N A E).push i).push y
  refine (splitThread_sat_l (n := 0) pairs Z.1 splitFormula η (Surface.sp_nil_m 13)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest).trans ?_
  have eq : (⟨fun j => ((Surface.sp_nil_m 13) j).eval η, η.free⟩ : Env M 0) = Definable.nilEnv b := by
    rw [Env.mk.injEq]
    exact ⟨funext (fun i => Fin.elim0 i), rfl⟩
  rw [eq]
  exact Iff.rfl

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
