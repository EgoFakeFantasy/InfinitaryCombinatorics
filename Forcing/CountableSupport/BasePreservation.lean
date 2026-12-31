import BaseThread
import BaseSerial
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

open YesMetaZFC.SetTheory.Internal

variable {ω A b δ F T γ D V : M.Domain}

/-- A stable side at an arbitrary cut suffices. The first term of
the cofinal sequence is chosen above that cut *before* fixing N and X. -/
theorem base_steps {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (cf : M.IsCofinality pairs ω γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (before : BaseBefore Z ω A b F T γ) :
    BaseSteps Z ω A b F T γ D V := by
  intro H K p α bits hp ha stable
  obtain_dep ⟨W, cofinal, size⟩ := (ZF.cf_omega_countable_l pairs zf hw).mp cf
  obtain_dep ⟨a, aw, lt⟩ := (cofinal.2.2 α).mp ha
  obtain_dep ⟨Q, _, cof, zero⟩ := ZF.cc_strict_cofinal_from_l pairs zf hw cofinal size aw
  have ag := cofinal.2.1 a aw
  have le := (cof.1.1.mem ag).transitive.memberSubset lt
  have late : Stable Z ω A b F T γ D V H p a :=
    fun j C S hj aj => stable j C S hj (fun t ht => aj t (le t ht))
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd ag
  obtain_dep ⟨f, splice⟩ := splice_seed Z hw γ D
  obtain_dep ⟨E, count, seed⟩ := add_four Z hw size f Q H K
  obtain_dep ⟨χ, I, N, X, m, τ, y, hull, inc, wn, _, _, _, _, _, pil, xa, moves,
    code, check, state, start⟩ :=
    uniform_start Z enum onto hw base rule pr it hd hv ag hb hr bits hp late count
  obtain ⟨_, fn, qn, _⟩ := seed N inc
  exact ⟨X, xa, fun _ _ seq tasks => base_serial Z enum onto it.1 hd hv hull
    (splice χ I N hull fn) pil cof qn wn ag (zero b it.1.empty) hb hr before hp bits xa
    moves code check state start seq tasks⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
