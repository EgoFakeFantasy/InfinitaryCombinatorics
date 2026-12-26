import InfinitaryCombinatorics.InnerModel.Lists.Short
import SquareLadder

/-! # Countable cofinality, via the internal ladder rank -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen.Square

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w γ χ : M.Domain}

theoremₛ omega_short (hw : M.IsOmega w) (wk : M.mem w χ) (card : M.IsCardinal I χ)
    (cf : M.IsCofinality I w γ) :
    ∃ A, ShortClub I χ γ A ∧ ∀ β, M.mem β γ → ¬ Oc_acc_d A β := by
  obtain_dep ⟨g,seq⟩ := cf.hasCofinalSequence
  obtainₛ B, rb := ⟪ranₛ(g)⟫ via Z, seq.isSetFunctionFromTo
  obtain_dep ⟨r,rank⟩ := range_rank Z seq rb
  have co := seq.range_isCofinalSubset Z.1 rb
  have unb : Jensen.CofinalIn B γ :=
    fun x xg => ((co.2.2 x).mp xg).imp fun y h => ⟨co.2.1 y h.1,h⟩
  have no := discrete Z hw co.1.1 co.2.1 unb (short_of_rank Z (fun _ h => h) rank)
  have none : ∀ β, M.mem β γ → ¬ Oc_acc_d B β :=
    fun β bg acc => no β ((acc_iff bg).mpr acc)
  exact ⟨B,⟨⟨⟨co.2.1,fun β bg acc => (none β bg acc).elim⟩,
    fun x xg => (co.2.2 x).mp xg⟩,w,r,rank,card.1.transitive w wk⟩,none⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
