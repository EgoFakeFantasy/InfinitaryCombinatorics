import BaseInvariant
import UniformStart

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A α B R b D V H J m τ N p X y : M.Domain}

theorem base_start (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (terminal : Cond_order_d M D V D) (pb : Entry_d M p b V)
    (table : Continuations Z ω A B R b D V H J) (hp : M.mem p D) (xa : M.mem X A)
    (code : KPair_d M y m τ) (check : Check_d M b p τ)
    (state : Row_pr_state_d pairs α B R b D N y)
    (start : ∀ U, Generic_d M B R B U → U m →
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U →
        Active M B D V U p ∧ Possible M ω B D V H p X U) :
    BaseState_d M B R b V J p X y := by
  obtain_dep ⟨s, σ, _, key, master, _⟩ := state
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M code key
  obtain_dep ⟨W, unit⟩ := KP.exists_singleton kp p
  obtain_dep ⟨η, ce, _⟩ := zf_check_l M zf row.base W
  refine ⟨m, τ, W, η, code, ?_, ce,
    check_mem_force_l row.order zf row.base check ce master.1 (row.top m master.1) ((unit p).mpr rfl)⟩
  intro r hr
  have eq := (unit r).mp hr
  subst r
  exact ⟨terminal.refl p hp, live_of_generics Z enum onto row table hp xa row.base pb master.1
    (fun U gen gm _ kept => (start U gen gm kept).2)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
