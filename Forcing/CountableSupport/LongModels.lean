import LongIterations
import YesMetaZFC.Model.Forcing.Applications.Continuum.CH

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/-- Convert the upstream CH bound into an actual bijection. The
reverse inequality follows from Cantor and the Hartogs property. -/
theorem ch_data (ch : CH_d pairs) : ∃ ω κ γ P, GroundCH_d pairs ω κ γ P := by
  obtain_dep ⟨ω, P, κ, hw, power, first, cap⟩ := ch
  have one : M.IsHartogsNumber pairs κ ω := first
  obtain_dep ⟨γ, two⟩ := ZF.exists_hartogsNumber zf pairs κ
  refine ⟨ω, κ, γ, P, hw, one, two, power, one.isCardinal zf pairs, ?_⟩
  apply Structure.Equinumerous.symm zf pairs
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨μ, lt, f, hf⟩ := ZF.ordinal_small_bound_l pairs zf one.1
    (show M.CardinalLess pairs P κ from ⟨cap, no⟩)
  obtain_dep ⟨g, hg⟩ := (one.2 μ (one.1.mem lt)).mp lt
  have cant := ZF.cardinalLess_powerSet zf pairs power
  exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs cant.1
    (ZF.exists_compositionInjection zf pairs hf hg))

/-- Start with the upstream collapse extension and take a countable
elementary substructure satisfying the same object theory. -/
theorem ch_ground :
    ∃ M : Structure.{1}, ∃ Z : M.Models ZFC, (∃ e : Nat → M.Domain, Function.Surjective e) ∧
      ∃ ω κ γ P, GroundCH_d (pairing Z) ω κ γ P := by
  obtain_dep ⟨N, hn⟩ := ch_model_l
  obtain ⟨a⟩ := N.nonempty
  obtain_dep ⟨M, _, transfer, _, _, e, onto⟩ :=
    FirstOrderSemantics.countable_env_l N hn.1 (Definable.nilEnv a)
  have h := (transfer _).mpr hn
  have z : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (Or.inl hs)⟩
  have sat := h.2 _ (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at sat
  exact ⟨M, z, ⟨e, onto⟩, ch_data z ((ch_sat_l (pairing z) z.1 (Definable.nilEnv (e 0))).mp
    (sat (fun _ => e 0)))⟩

variable {ω κ γ P : M.Domain}

theorem Miller.extension_model (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (data : GroundCH_d pairs ω κ γ P) :
    ∃ δ b F K D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula))
        (Definable.nilEnv ω) δ F K ∧ Entry_d M γ D F ∧ Entry_d M γ V K ∧ Generic_d M D V D U ∧
      let N := extension_l M zf D V D U
      ∃ (z : N.Models ZFC) (w k g Q : N.Domain),
        let I := pairing z
        N.IsOmega w ∧ N.IsHartogsNumber I k w ∧ N.IsHartogsNumber I g k ∧
        N.IsPowerSetOf Q w ∧ N.IsCardinalOf I g Q ∧
        LeastSize I g (DominatingFamily I w) := by
  obtain ⟨hw, one, two, power, ch⟩ := data
  obtain_dep ⟨δ, b, F, K, D, V, succ, it, hd, hv⟩ := Miller.iteration Z hw two.1
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ st.base))
  obtain_dep ⟨z, e, _, _, _, nat, first, second, _, dom, Q, py, size⟩ :=
    Miller.omega_two Z hw one two power ch it hd hv gen
  exact ⟨δ, b, F, K, D, V, U, succ, it, hd, hv, gen, z, e ω, e κ, e γ, Q,
    nat, first, second, py, size, dom⟩

theorem Mathias.extension_model (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (data : GroundCH_d pairs ω κ γ P) :
    ∃ δ b F K D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor (Definable.nameSchema Mathias.formula))
        (Definable.nilEnv ω) δ F K ∧ Entry_d M γ D F ∧ Entry_d M γ V K ∧ Generic_d M D V D U ∧
      let N := extension_l M zf D V D U
      ∃ (z : N.Models ZFC) (w k g Q : N.Domain),
        let I := pairing z
        N.IsOmega w ∧ N.IsHartogsNumber I k w ∧ N.IsHartogsNumber I g k ∧
        N.IsPowerSetOf Q w ∧ N.IsCardinalOf I g Q ∧
        LeastSize I g (UnboundedFamily I w) ∧ LeastSize I g (SplittingFamily N w) ∧
        LeastSize I g (DominatingFamily I w) := by
  obtain ⟨hw, one, two, power, ch⟩ := data
  obtain_dep ⟨δ, b, F, K, D, V, succ, it, hd, hv⟩ := Mathias.iteration Z hw two.1
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ st.base))
  obtain_dep ⟨z, e, _, _, _, nat, first, second, _, ub, split, dom, Q, py, size⟩ :=
    Mathias.omega_two Z hw one two power ch it hd hv gen
  exact ⟨δ, b, F, K, D, V, U, succ, it, hd, hv, gen, z, e ω, e κ, e γ, Q,
    nat, first, second, py, size, ub, split, dom⟩

end InfinitaryCombinatorics.CountableSupport
