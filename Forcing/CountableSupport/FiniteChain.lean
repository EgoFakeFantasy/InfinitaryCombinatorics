import StemChain
import DefinableCohen
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.RecursionCCC

/-! Transfer the single-step chain condition to every row of a finite
support iteration. The order is recomputed inside each intermediate
extension, so the promise sets need not come from the ground. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Definable

variable (φ : UnarySchema 2)

structure IsCCC extends Ordered.{u} φ where
  ccc : ∀ (N : Structure.{u}) (nz : N.Models ZFC) (η : Env N 2),
    Formula.satisfies η (carrier φ).code.erase →
      ∃ ω, N.IsOmega ω ∧ Ccc_d N
        (kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz))))
        ω (η.bound 0) (η.bound 1) (η.bound 0)

theoremₛ chain_rule (spec : IsCCC.{u} φ) (ρ : Env M 0) :
    Row_ccc_rule_d pairs (successor (nameSchema φ)) ρ := by
  intro δ F G b D V sys _ output
  obtain_dep ⟨α, B, R, A, T, t, ha, hb, hr, raw, step⟩ :=
    (successor_denote Z (nameSchema φ) ρ δ F G b D V).mp output
  have st := sys.stages α B R hb hr
  obtain_dep ⟨A', T', t', _, _, nt, _, ord, _, uniq⟩ :=
    ordered_factor Z φ spec.toOrdered ρ α B R b st
  obtain ⟨rfl, rfl, rfl⟩ := uniq A T t raw
  refine ⟨α, B, R, ha, hb, hr, _, _, _, nt, ord, ?_, step⟩
  exact forces_carrier Z φ ρ st raw _ (ccc_exists_m_freeClosed _ _ rfl rfl)
    (fun N nz η h => (ccc_exists_sat_l
      (kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz))))
      nz.1 η .newest (.bound 1)).mpr (spec.ccc N nz η h))

theoremₛ chain (spec : IsCCC.{u} φ) {ω b δ F G} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (nameSchema φ)) (nilEnv ω) δ F G) :
    ∀ i D V, Entry_d M i D F → Entry_d M i V G → Ccc_d M pairs ω D V D :=
  row_iteration_ccc_l Z hw
    (order_rule_for Z false hw (ordered_factor Z φ spec.toOrdered (nilEnv ω)))
    (chain_rule Z φ spec (nilEnv ω)) it

theoremₛ cohen_chain : IsCCC.{u} omegaCohen := by
  refine ⟨omegaCohen_spec.projections.toOrdered, ?_⟩
  intro N nz η h
  obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff η omegaCohen.code.erase).mp h
  obtain_dep ⟨w, _, pos, _⟩ := (omegaCohen_iff nz (η.push x)).mp hx
  obtain_dep ⟨ν, hν, _, _, cc, _⟩ := cohen_spec_forcing_l N nz pos
  exact ⟨ν, hν, cc⟩

end Definable

theoremₛ Stem.chain (C R : BinarySchema 1) (base : Stem.Base.{u} C)
    (free : Stem.FreeSide.{u} C) : Definable.IsCCC.{u} (Stem.formula C R) := by
  refine ⟨Stem.ordered C R base, ?_⟩
  intro N nz η h
  obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff η (Stem.formula C R).code.erase).mp h
  obtain_dep ⟨ω, hw, pos⟩ := (Stem.formula_iff nz C R (η.push x)).mp hx
  exact ⟨ω, hw, Stem.ccc nz free hw pos⟩

theoremₛ Hechler.chain : Definable.IsCCC.{u} Hechler.formula :=
  Stem.chain _ _ Stem.natStem_base Stem.natStem_free

theoremₛ EventuallyDifferent.chain : Definable.IsCCC.{u} EventuallyDifferent.formula :=
  Stem.chain _ _ Stem.natStem_base Stem.natStem_free

theoremₛ AntiLocalization.chain : Definable.IsCCC.{u} AntiLocalization.formula :=
  Stem.chain _ _ Stem.antiStem_base Stem.antiStem_free

end InfinitaryCombinatorics.CountableSupport
