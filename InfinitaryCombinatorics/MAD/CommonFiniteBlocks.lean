import InfinitaryCombinatorics.Invariants.PatternPacking
import InfinitaryCombinatorics.MAD.FiniteBlocksRB

/-!
# Simultaneous finite-block projections below 𝔟

For each of the old reductions, every sufficiently late new interval
contains a whole nonempty old fibre. Saturating inside such intervals
allows all reductions to use one map. This argument needs only the
individual reductions to Fin.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants Invariants.Cichon
open PcfProject.Ideal (finiteSet)

variable {I : Type} (J : I → SetIdeal ℕ)

theorem common_fin_rb (size : #I < boundingNumber) (ad : ∀ i, Admissible (J i))
    (rb : ∀ i, RudinBlass (finiteSet ℕ) (J i)) :
    ∃ q : ℕ → ℕ, Function.Surjective q ∧ FiniteToOne q ∧
      ∀ i, (J i).pushforward q = finiteSet ℕ := by
  choose f fin eq using fun i => (show ∃ f, FiniteToOne f ∧
    (J i).pushforward f = finiteSet ℕ from rb i)
  have fresh (i : I) (m : ℕ) : ∃ a, ∀ k, f i k = f i a → m ≤ k := by
    obtain ⟨a,out⟩ := (fin i _ ((finite_lt_nat m).image (f i))).exists_notMem
    exact ⟨a,fun k e => le_of_not_gt fun lt => out ⟨k,lt,e⟩⟩
  choose a lo using fresh
  choose u upper using fun i m => (fin i _ (finite_singleton (f i (a i m)))).bddAbove
  obtain ⟨g,dom⟩ := bound_family size u
  let p := stop g 0
  have inc : StrictMono p := stop_lt g 0
  have ex (k : ℕ) : ∃ n, k < p (n+1) := ⟨k,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let q (k : ℕ) := Nat.find (ex k)
  have bound (k : ℕ) : k < p (q k + 1) := Nat.find_spec (ex k)
  have read (n k : ℕ) (left : p n ≤ k) (right : k < p (n+1)) : q k = n :=
    le_antisymm (Nat.find_min' (ex k) right) (le_of_not_gt fun lt =>
      ((bound k).trans_le (inc.monotone (Nat.succ_le_of_lt lt))).not_ge left)
  have fq : FiniteToOne q := by
    apply (finiteToOne_iff _).mpr
    intro n
    exact (finite_lt_nat (p (n+1))).subset fun k h => (show q k = n from h) ▸ bound k
  refine ⟨q,fun n => ⟨p n,read n _ le_rfl (inc (Nat.lt_succ_self n))⟩,fq,fun i => ?_⟩
  refine PcfProject.Ideal.ext fun s => ⟨fun hs => ?_,fun hs =>
    (ad i).finite_small (fq {n | s n} hs)⟩
  change {n | s n}.Finite
  let T := {y | ∀ k, f i k = y → s (q k)}
  have small : (finiteSet ℕ).Small (· ∈ T) := by
    rw [← eq i]
    change (J i).Small (fun k => f i k ∈ T)
    exact (J i).subset_small hs fun k h => h k rfl
  obtain ⟨N,hN⟩ := dom i
  apply ((finite_lt_nat N).union ((fin i T small).image q)).subset
  intro n hn
  rcases lt_or_ge n N with low | high
  · exact Or.inl low
  have same (k) (hk : f i k = f i (a i (p n))) : q k = n := by
    apply read n k (lo i _ k hk)
    have mem : k ∈ f i ⁻¹' {f i (a i (p n))} := hk
    exact Nat.lt_succ_of_le (((upper i (p n) mem).trans
      (hN _ (high.trans (inc.id_le n)))).trans (le_hull g le_rfl))
  refine Or.inr ⟨a i (p n),?_,same _ rfl⟩
  exact fun k hk => (same k hk).symm ▸ (show s n from hn)

theorem common_fin_rb_of_fsigma (size : #I < boundingNumber) (ad : ∀ i, Admissible (J i))
    (fs : ∀ i, FSigma (J i)) :
    ∃ q : ℕ → ℕ, Function.Surjective q ∧ FiniteToOne q ∧
      ∀ i, (J i).pushforward q = finiteSet ℕ :=
  common_fin_rb J size ad fun i => (fs i).fin_rb (ad i)

end InfinitaryCombinatorics.SetIdeal
