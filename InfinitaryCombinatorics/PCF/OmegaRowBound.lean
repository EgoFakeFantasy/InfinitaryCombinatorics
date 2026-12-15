import InfinitaryCombinatorics.PCF.OmegaSuccessors
import InfinitaryCombinatorics.PCF.GeneratorCutTransfer
import InfinitaryCombinatorics.PCF.FullGeneratorSystem

/-!
# Detecting every finite level below a cofinal generator

A smooth system on the disjoint union of all the rows is enough.
On a set with a common finite threshold, meeting the ω+1 row
cofinally forces the label to be at least the cut's ω+1 successor.
Only the **global** finite-row spectrum conditions are used for
this lower bound. No computation of a prefix product modulo the
bounded ideal enters.

Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7, Claim 2.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {μ ν : Cardinal.{u}}

/-- The distinguished column at height zero represents the ω+1
row. Positive heights enumerate exactly the regular finite rows. -/
noncomputable def rowArray (k : I → Cardinal.{u}) (p : I × ℕ) : Cardinal.{u} :=
  match p.2 with
  | 0 => Order.succ (omegaStep (k p.1))
  | n+1 => finStep (k p.1) (n+1)

theorem rowArray_regular (hk : ∀ j, ℵ₀ ≤ k j) (p : I × ℕ) : (rowArray k p).IsRegular := by
  rcases p with ⟨i,_|n⟩
  · exact isRegular_succ ((hk i).trans (lt_omegaStep _).le)
  · exact finStep_regular (hk i) n

theorem rowArray_progressive (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ i, #I < k i)
    (p : I × ℕ) : #(I × ℕ) < rowArray k p := by
  have hb : #(I × ℕ) ≤ k p.1 := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' (hp _).le (hk _)).trans_eq (mul_eq_self (hk _))
  rcases p with ⟨i,_|n⟩
  · exact hb.trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
  · exact hb.trans_lt (lt_finStep_succ _ n)

/-- The lower bound at a cut, before any arithmetic control at
that cut. The set witnessing the common finite threshold can be
stationary; it need not be closed. -/
theorem omega_row_lower [LinearOrder I] (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ i, #I < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    {B : Cardinal.{u} → Set (I × ℕ)} (hB : JechSystem (rowArray k) B)
    {E : Set I} {m : ℕ}
    (hf : ∀ j ∈ E, ∀ n ≥ m, (j,n+1) ∈ B (Order.succ (omegaStep (k j))))
    (hs : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) E τ →
      τ ∈ range (fun j => finStep (k j) (n+1)))
    (he : ∀ i ∈ E, (k i).IsSingular)
    (hl : ∀ i ∈ StrictLimitPoints E, (k i).IsSingular) :
    CofinalGeneratorBound (fun j => Order.succ (omegaStep (k j))) k
      (fun τ => (fun j => (j,0)) ⁻¹' B τ) E μ := by
  have hr := rowArray_regular hk
  intro i hi τ ht hh
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ E) hi)
  have hreg : τ.IsRegular := by
    obtain ⟨j,hj,_⟩ := hh 0 (hl i hi).pos
    by_contra hn
    have hempty := hB.empty τ (fun h => hn h.1)
    have hj' : (j,0) ∈ B τ := hj.2
    rw [hempty] at hj'
    exact hj'
  have hfinite (n : ℕ) (hn : m ≤ n) : finStep (k i) (n+1) ≤ τ := by
    let p (j : I) := (j,n+1)
    let f (j : I) := finStep (k j) (n+1)
    have hrf (j) : (f j).IsRegular := finStep_regular (hk _) n
    have hpf (j) : #I < rowArray k (p j) := (hp _).trans (lt_finStep_succ _ n)
    have hcof : CofinalAt f (E ∩ (p ⁻¹' B τ)) (k i) := by
      intro ξ hξ
      obtain ⟨t,ht',hkt⟩ := hc i hlim _ hξ
      obtain ⟨s,_,hts,hsi⟩ := hi.2 t ht'
      obtain ⟨z,hz,hsz,hzi⟩ := hi.2 s hsi
      have hsk : Order.succ (omegaStep (k s)) < k i :=
        (hl i hi).isSuccLimit.succ_lt
          ((omegaStep_le (hg hsz) (he z hz)).trans_lt (hg hzi))
      obtain ⟨j,hj,hhigh,_⟩ := hh _ hsk
      have hsj : s < j := by
        by_contra! hle
        have hω : omegaStep (k j) ≤ omegaStep (k s) :=
          ciSup_le fun r => ((finStep_strictMono_base r).monotone (hg.monotone hle)).trans
            (finStep_lt_omegaStep _ _).le
        exact hhigh.not_ge (Order.succ_le_succ hω)
      have hin : p j ∈ B τ := hB.transitive τ (j,0) hj.2 (hf j hj.1.1 n hn)
      exact ⟨j,⟨hj.1.1,hin⟩,hkt.trans ((hg (hts.trans hsj)).trans (lt_finStep_succ _ n)),
        finStep_lt (hg hj.1.2) (hl i hi) _⟩
    obtain ⟨ρ,hlo,_,hρ⟩ := cofinal_support_pp (hl i hi) hrf hcof
    have hb : ρ ≤ τ := Order.lt_succ_iff.mp
      ((below_iff_onSupport hrf).mp ((hB.generates τ).comap p hr hpf).small ρ
        (hρ.mono inter_subset_right))
    obtain ⟨j,hj⟩ := hs n ρ (hb.trans_lt ht) (hρ.mono inter_subset_left)
    have hji : k i ≤ k j := by
      by_contra! hlt
      exact (finStep_lt hlt (hl i hi) (n+1)).not_ge
        (((Order.le_succ _).trans hlo).trans_eq hj.symm)
    exact ((finStep_strictMono_base _).monotone hji).trans (hj.le.trans hb)
  have hω : omegaStep (k i) ≤ τ := ciSup_le fun n =>
    ((finStep_strictMono _).monotone ((le_max_left n m).trans (Nat.le_succ _))).trans
      (hfinite _ (le_max_right n m))
  apply Order.succ_le_iff.mpr
  exact hω.lt_of_ne fun he => (omegaStep_singular (hk i)).not_isRegular (he.symm ▸ hreg)

end InfinitaryCombinatorics.PCF
