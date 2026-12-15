import SplitThread
import SplitSerial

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

variable {ω b F T δ γ D V A : M.Domain}

/-- A countable collection of ground parameters may be required
before applying the preservation theorem at proper subintervals.
The parameter set does not depend on the eventual choice of X. -/
def SplitPrefixes (ω b F T γ A : M.Domain) : Prop :=
  ∃ E, M.CardinalLessOrEqual pairs E ω ∧
    ∀ χ I N, Hsub_d pairs ω χ I N → M.MemberSubset E N →
      M.mem ω N → M.mem F N → M.mem T N → M.mem b N →
      (∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β) →
      ∀ X, M.mem X A → (∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X) →
        SplitIntervals Z ω b F T γ N X

theorem split_steps_of_intervals {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (cf : M.IsCofinality pairs ω γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (small : SplitPrefixes Z ω b F T γ A) :
    SplitSteps Z ω A b F T γ D V := by
  obtain_dep ⟨E, size, intervals⟩ := small
  obtain_dep ⟨Q, cof⟩ := cf.hasCofinalSequence
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf ω
  obtain_dep ⟨t, L, graph, pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b P
  obtain_dep ⟨Y, count, seed⟩ := add_four Z hw size P L Q γ
  intro W H K p J _ bits hp sch rich
  obtain_dep ⟨χ, I, N, X, hull, inc, wn, fn, tn, bn, pn, pil, xa, split, moves⟩ :=
    uniform_split_moves Z hw fam rule pr it hd hv bits hp rich sch count
  obtain ⟨en, hP, ln, qn, _⟩ := seed N inc
  have pil' := intervals χ I N hull en wn fn tn bn pil X xa split
  exact ⟨X, xa, fun _ _ seq tasks => split_serial Z enum onto it.1 hd hv hull fn tn bn
    power ⟨hP, L, t, ln, graph, pt⟩ split pil' cof qn wn hp pn moves seq tasks⟩

/-- Countable-cofinality preservation from splitting over lifted
hulls on proper initial intervals of the given iteration. -/
theorem omega_split_of_intervals {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (fam : OmegaSplit_d M ω A)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (cf : M.IsCofinality pairs ω γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (small : SplitPrefixes Z ω b F T γ A)
    {U} (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z (fun L _ => OmegaSplit_d L) ω A b D V U := by
  obtain_dep ⟨_, cof⟩ := cf.hasCofinalSequence
  exact split_of_serial Z hw rule it cof.isLimitOrdinal hd hv enum onto fam.1
    (split_steps_of_intervals Z enum onto hw fam rule pr it cf hd hv small) gen
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
