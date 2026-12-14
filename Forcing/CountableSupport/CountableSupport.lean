import NamedStep
import Reading

/-! Countable-support iterations in the internal forcing semantics.
A generic exists from an external enumeration of the ground. No such
enumeration is used for the construction, preservation or reading theorem. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {n : Nat} {ψ : BinarySchema (n+4)} {ρ : Env M n}

/-- The earlier name is evaluated in the same final quotient as the
original real. This avoids comparing domains of two different quotients. -/
noncomputable def Reads (ω γ F G b D V : M.Domain) (U : M.Domain → Prop) : Prop :=
  let E := extension_l M zf D V D U
  E.Models ZFC ∧ ∃ e : M.Domain → E.Domain,
    (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
    Function.Injective e ∧ E.IsOmega (e ω) ∧
    ∀ X, E.MemberSubset X (e ω) → ∃ α B R r,
      M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R G ∧
      Generic_d M B R B (fun p => M.mem p B ∧ U p) ∧
      Name_d M B r ∧ Qval_d M D V D U r X

/-- Include stage γ by using length γ+1. The factor supplies only a
definition and its single-step proof. All rows and links are constructed. -/
theorem iterate {ω γ cf} (hw : M.IsOmega ω) (hc : M.IsCofinality pairs cf γ)
    (large : M.mem ω cf) (factor : ProperFactor ψ ρ) :
    ∃ δ b F G D V, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor ψ) ρ δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧
      (∀ α B R, Entry_d M α B F → Entry_d M α R G → Proper_d pairs ω B R B) ∧
      ∀ U, Generic_d M D V D U → Reads Z ω γ F G b D V U := by
  obtain_dep ⟨f, hf⟩ := hc.hasCofinalSequence
  obtain_dep ⟨δ, hδ⟩ := KP.exists_successor (ZF.modelsKP zf) γ
  have ord := KP.successor_isOrdinal (ZF.modelsKP zf) hf.isLimitOrdinal.1 hδ
  obtain ⟨rule, pr⟩ := rules Z hw factor
  obtain_dep ⟨b, F, G, it, stages⟩ := row_iteration_proper_exists_l Z hw ord rule pr
  obtain_dep ⟨D, hd⟩ := (it.1.conditions.2.2 γ).mp hδ.predecessor_mem
  obtain_dep ⟨V, hv⟩ := (it.1.relations.2.2 γ).mp hδ.predecessor_mem
  exact ⟨δ, b, F, G, D, V, hδ, it, hd, hv, stages,
    fun _ gen => read_reals Z hw rule pr it hc large hd hv gen⟩

/-- Produce a generic extension as well when the model is externally countable. -/
theorem extension {ω γ cf} (hw : M.IsOmega ω) (hc : M.IsCofinality pairs cf γ)
    (large : M.mem ω cf) (factor : ProperFactor ψ ρ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ δ b F G D V U, M.SuccessorOf δ γ ∧
      Row_iteration_d pairs true ω b (successor ψ) ρ δ F G ∧
      Entry_d M γ D F ∧ Entry_d M γ V G ∧ Proper_d pairs ω D V D ∧
      Generic_d M D V D U ∧ Reads Z ω γ F G b D V U := by
  obtain_dep ⟨δ, b, F, G, D, V, hδ, it, hd, hv, stages, read⟩ := iterate Z hw hc large factor
  have st := it.1.stages γ D V hd hv
  have nz : b ≠ D := fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) D (eq ▸ st.base)
  obtain_dep ⟨U, gen, _⟩ := internal_generic_l st.order enum onto st.base nz
  exact ⟨δ, b, F, G, D, V, U, hδ, it, hd, hv, stages γ D V hd hv, gen, read U gen⟩

end InfinitaryCombinatorics.CountableSupport
