import InfinitaryCombinatorics.PCF.TerminalCutLaw

/-!
# A finite upper test by simultaneous avoidance

When the product's cofinality exceeds χ, an upper cut at the
m-th successor of χ is determined by finitely many generators.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {a : I → Cardinal.{u}} {B : Cardinal.{u} → Set I}
  {χ ν : Cardinal.{u}} {U : Ideal I}

/-- No generator from the first m positive successors of χ hits x. -/
def aboveFiniteBand (B : Cardinal.{u} → Set I) (χ : Cardinal.{u}) (m : ℕ) (x : I) : Prop :=
  ∀ n < m, x ∉ B (finStep χ (n+1))

theorem aboveFiniteBand.eventually_iff (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #I < a x)
    (hB : JechSystem a B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length ν)) (hl : χ < ν) (m : ℕ) :
    U.Eventually (aboveFiniteBand B χ m) ↔ finStep χ m < ν := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨j,hj⟩ := mem_finStep_interval hl hn
    apply ultra_generator hr hp (hB.generates ν) hu ht
    exact U.subset_small h fun i hi hv => hv j.val j.isLt (hj ▸ hi)
  induction m with
  | zero => exact fun _ => U.eventually_of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro hm
    have he := ih (((finStep_strictMono _) (Nat.lt_succ_self m)).trans hm)
    have hn : U.Eventually fun i => i ∉ B (finStep χ (m+1)) :=
      (hu.eventually_or_eventually_not (B (finStep χ (m+1)))).resolve_left
        fun h => hm.not_ge (hB.tcf_le_of_mem hu ht h)
    apply U.eventually_mono (U.eventually_and he hn)
    intro i hi n h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | ht'
    · exact hi.2
    exact hi.1 n ht'

end InfinitaryCombinatorics.PCF
