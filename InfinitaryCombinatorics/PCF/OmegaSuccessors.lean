import InfinitaryCombinatorics.PCF.StationarySuccessorTransfer
import InfinitaryCombinatorics.PCF.ClosedSmooth

/-!
# Successor towers of length ω and the next generator

A transport step for Gitik–Schindler–Shelah, Sh:805, Theorem 2.7:
at a cut with minimal pseudopower, the ω+1 label lies in a closed
generator exactly when the generator contains infinitely many
of the finite labels. An arbitrary sequence of finite heights
unbounded in ω suffices. A smooth sequence then contains all
sufficiently high finite labels, not just the unbounded set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {B : I → Set I}
  {κ μ : Cardinal.{u}} {d : I} {r : ℕ → I}

theorem finStep_strictMono_base (n : ℕ) :
    StrictMono (fun κ : Cardinal.{u} => finStep κ n) := by
  intro κ μ h
  induction n with
  | zero => exact h
  | succ n ih =>
    change finStep κ (n+1) < finStep μ (n+1)
    rw [finStep_succ, finStep_succ]
    exact Order.succ_lt_succ ih

/-- The limit of the finite successors, not its successor. -/
noncomputable def omegaStep (κ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ n : ℕ, finStep κ n

theorem finStep_lt_omegaStep (κ : Cardinal.{u}) (n : ℕ) :
    finStep κ n < omegaStep κ :=
  ((finStep_strictMono κ) (Nat.lt_succ_self n)).trans_le
    (le_ciSup Cardinal.bddAbove_of_small (n+1))

theorem lt_omegaStep (κ : Cardinal.{u}) : κ < omegaStep κ :=
  finStep_lt_omegaStep κ 0

theorem omegaStep_le (h : κ < μ) (hm : μ.IsSingular) : omegaStep κ ≤ μ :=
  ciSup_le fun n => (finStep_lt h hm n).le

theorem below_omegaStep {ξ : Cardinal.{u}} (h : ξ < omegaStep κ) :
    ∃ n : ℕ, ξ < finStep κ (n+1) := by
  by_contra! hn
  exact h.not_ge (ciSup_le fun n =>
    ((finStep_strictMono κ) (Nat.lt_succ_self n)).le.trans (hn n))

theorem omegaStep_singular (h : ℵ₀ ≤ κ) : (omegaStep κ).IsSingular := by
  have hs := h.trans_lt (lt_omegaStep κ)
  let b (i : ULift.{u} ℕ) := finStep κ (i.down+1)
  have hb : FactorLimit b (omegaStep κ) := by
    refine ⟨aleph0_pos.trans hs,fun ξ hξ => ?_⟩
    obtain ⟨n,hn⟩ := below_omegaStep hξ
    exact ⟨⟨n⟩,hn,finStep_lt_omegaStep _ _⟩
  exact ⟨hs.le,(hb.cof_le.trans_lt (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hs)).ne⟩

/-- Every unbounded collection of positive finite levels sees the
ω+1 label when pp at the limit is minimal. -/
theorem omegaStep_support (hk : ℵ₀ ≤ κ) (hr : ∀ i, (a i).IsRegular)
    (he : pseudopower (omegaStep κ) = Order.succ (omegaStep κ))
    (hf : ∀ n, a (r n) = finStep κ (n+1)) {S : Set I}
    (hS : ∀ n : ℕ, ∃ m ≥ n, r m ∈ S) :
    OnSupport a S (Order.succ (omegaStep κ)) := by
  obtain ⟨τ,ht,hb,hw⟩ := cofinal_support_pp (S := S) (omegaStep_singular hk) hr
    (by
      intro ξ hξ
      obtain ⟨n,hn⟩ := below_omegaStep hξ
      obtain ⟨m,hm,hs⟩ := hS n
      refine ⟨r m,hs,?_⟩
      rw [hf]
      exact ⟨hn.trans_le ((finStep_strictMono κ).monotone (Nat.succ_le_succ hm)),
        finStep_lt_omegaStep _ _⟩)
  rwa [le_antisymm ht (hb.trans_eq he)]

/-- The generator at ω+1 catches all high finite levels. -/
theorem omegaStep_tail (hk : ℵ₀ ≤ κ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (he : pseudopower (omegaStep κ) = Order.succ (omegaStep κ))
    (hf : ∀ n, a (r n) = finStep κ (n+1))
    {T : Set I} (hg : Generates a (Order.succ (omegaStep κ)) T) :
    ∃ n : ℕ, ∀ m ≥ n, r m ∈ T := by
  obtain ⟨ξ,hξ,ht⟩ := hg.tail_of_minimal_pp (omegaStep_singular hk) hr hp he
  obtain ⟨n,hn⟩ := below_omegaStep hξ
  refine ⟨n,fun m hm => ht _ ?_ ?_⟩
  · rw [hf]
    exact hn.trans_le ((finStep_strictMono κ).monotone (Nat.succ_le_succ hm))
  · rw [hf]
    exact finStep_lt_omegaStep _ _

theorem SmoothOn.omegaStep_iff (h : SmoothOn a a B)
    (hc : ∀ i, pcfClosure a (B i) = B i)
    (hk : ℵ₀ ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (he : pseudopower (omegaStep κ) = Order.succ (omegaStep κ))
    (hf : ∀ n, a (r n) = finStep κ (n+1))
    (hd : a d = Order.succ (omegaStep κ)) (z : I) :
    d ∈ B z ↔ ∀ n : ℕ, ∃ m ≥ n, r m ∈ B z := by
  constructor
  · intro hz n
    have hg := h.generates d
    rw [hd] at hg
    obtain ⟨n₀,hn⟩ := omegaStep_tail hk hr hp he hf hg
    exact ⟨_,le_max_left n n₀,h.transitive z d d hz rfl
      (hn (max n n₀) (le_max_right _ _))⟩
  · intro ht
    rw [← hc z]
    change OnSupport a (B z) (a d)
    rw [hd]
    exact omegaStep_support hk hr he hf ht

end InfinitaryCombinatorics.PCF
