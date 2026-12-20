import InfinitaryCombinatorics
import Lean

/-! Exercise the real default native import: declaration names inherited from R0 do not
make the historical modules or papers native dependencies. -/
open Set Cardinal InfinitaryCombinatorics

example {X : Type*} (A : Set (Set X)) (hA : A.Countable) :
    R0.FinIntersecting A := finIntersecting_of_countable A hA

example : ℵ₁ ≤ R0.splittingNumber := aleph_one_le_splittingNumber

#check InfinitaryCombinatorics.Invariants.pseudoIntersectionNumber_eq_towerNumber
#check InfinitaryCombinatorics.Invariants.Cichon.diagram
#check InfinitaryCombinatorics.PCF.progressive_maximum

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject

example (a : ℕ → Cardinal.{0}) (r : ∀ n, (a n).IsRegular)
    (p : ∀ n, ℵ₀ < a n) :
    ∃ (e : ℕ → ℕ) (η : Cardinal.{0}), StrictMono e ∧ Nonempty (TailScale (a ∘ e) (Point η)) ∧
      (∀ d : ℕ → ℕ, StrictMono d → HasTrueCofinality
        (frame (a ∘ e ∘ d) (SetIdeal.ofFilter Filter.atTop)) (length η)) := by
  have p' (n) := mk_nat.trans_lt (p n)
  obtain ⟨η,e,h⟩ := normalize_ladder r p'
  refine ⟨e,η,h.strictMono,h.scale r p',fun d hd => ?_⟩
  exact (h.tcf_on r p' (h.strictMono.comp hd)
    (by rintro _ ⟨i,rfl⟩; exact mem_range_self _)).2

end InfinitaryCombinatorics.PCF

open Lean Elab Command in
run_elab do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`Formalizations).isPrefixOf m || (`YesMetaZFC).isPrefixOf m ||
        (`R0).isPrefixOf m || (`InfinitaryCombinatorics.PCF.Sh805).isPrefixOf m ||
        (`InfinitaryCombinatorics.Forcing.Boolean).isPrefixOf m ||
        (`InfinitaryCombinatorics.Constructible).isPrefixOf m ||
        (`InfinitaryCombinatorics.InnerModel).isPrefixOf m ||
        m == `InfinitaryCombinatorics.PCF then
      throwError "Optional module in the native import closure: {m}"
  logInfo "Base import isolation passed"
