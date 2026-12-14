import DensityInduction
import YesMetaZFC.SetTheory.Continuum

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GroundCH_d / groundCH_m (ω κ γ P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ hartogs_sat_l(κ, ω) ∧ hartogs_sat_l(γ, κ) ∧
    Formula.satisfies_isPowerSet_iff(P, ω) ∧ Formula.satisfies_isCardinalOf_iff(κ, P)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllBases_d / allBases_m (γ F K κ) in M using I :=
  ⟪∀ i B R, i ∈ γ → entry_sat_l(i, B, F) → entry_sat_l(i, R, K) → hasBasis_sat_l(B, R, κ)⟫

variable {ω κ P γ δ F K b : M.Domain} {ρ : Env M 0} {φ : UnarySchema 2}

/-- The full row history and density estimate are ground formulas.
Reflect just these formulas with their parameters. The generic and its
extension are never transferred between externally different models. -/
theorem prefix_density (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ) (power : M.IsPowerSetOf P ω)
    (ch : M.IsCardinalOf pairs κ P) (spec : Definable.IsProper.{u} φ)
    (small : RealSized.{u} φ) (sep : SepFactor.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K) :
    PrefixDensity pairs γ F K κ := by
  let σ : Env M 8 := (((((((ρ.push ω).push κ).push γ).push P).push b).push δ).push F).push K
  let rule := successor (Definable.nameSchema φ)
  let hist := row_iteration_s rule true
  let args : Fin 3 → Term 8 := Fin.cases (.bound 2) (Fin.cases (.bound 3) (fun _ => .bound 7))
  let A : Formula 1 8 := .conj (groundCH_m (.bound 7) (.bound 6) (.bound 5) (.bound 4))
    (binary_pred_m hist args (.bound 1) .newest)
  let B : Formula 1 8 := allBases_m (.bound 5) (.bound 1) .newest (.bound 6)
  have closed : A.FreeClosed := by
    simp only [A, Definitional.Formula.FreeClosed]
    exact ⟨groundCH_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      binary_pred_closed_l _ _ _ _ (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl⟩
  have read (N : Structure.{u}) (nz : N.Models ZFC) (η : Env N 8) (ε : Env N 0)
      (free : ε.free = η.free) : Formula.satisfies η A ↔
        GroundCH_d (pairing nz) (η.bound 7) (η.bound 6) (η.bound 5) (η.bound 4) ∧
        Row_iteration_d (pairing nz) true (η.bound 7) (η.bound 3) rule ε
          (η.bound 2) (η.bound 1) (η.bound 0) := by
    simp only [A, Formula.satisfies_conj_iff, groundCH_sat_l (pairing nz) nz.1, binary_pred_sat_l]
    have eq : (⟨fun i => (args i).eval η, η.free⟩ : Env N 3) =
        (row_op_env_l ε (η.bound 7) (η.bound 3)).push (η.bound 2) := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), free.symm⟩
    rw [eq]
    exact and_congr Iff.rfl (row_iteration_denote_l (pairing nz) nz.1 rule ε true _ _ _ _ _)
  have input := (read M Z σ ρ rfl).mpr ⟨⟨hw, one, two, power, ch⟩, it⟩
  apply (allBases_sat_l pairs Z.1 σ (.bound 5) (.bound 1) .newest (.bound 6)).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ := ZFC) A B closed
    (allBases_m_freeClosed _ _ _ _ rfl rfl rfl rfl) _ Z σ input
  intro N nz enum onto η hs
  let ε : Env N 0 := ⟨Fin.elim0, η.free⟩
  obtain ⟨⟨nw, first, second, pw, ax⟩, history⟩ := (read N nz η ε rfl).mp hs
  exact (allBases_sat_l (pairing nz) nz.1 η (.bound 5) (.bound 1) .newest (.bound 6)).mpr
    (countable_density nz enum onto nw first second pw ax spec small sep history)

end InfinitaryCombinatorics.CountableSupport
