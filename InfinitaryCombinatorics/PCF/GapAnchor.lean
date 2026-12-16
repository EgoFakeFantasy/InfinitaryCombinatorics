import InfinitaryCombinatorics.PCF.ScaleCutOmission

/-!
# Actual addresses of an eventually translated row sequence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}

/-- A *single* original station s accounts for all sufficiently late
values. Its finite offset d from t is independent of n and the law. -/
def GapAnchor (k : Point δ → Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) : Prop :=
  ∃ s ≥ t, ∃ d b : ℕ, k s = finStep (k t) d ∧
    horizontalRow k 0 s = horizontalRow k 0 t ∧
    ∀ n ≥ b, c (n+1) = finStep (k s) (a+n+1)

theorem FirstGapLadder.anchor (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) {d b : ℕ}
    (he : ∀ n ≥ b, c (n+1) = finStep (k t) (a+n+d+1)) :
    GapAnchor k t a c := by
  have eq (n) : c (n+1) = finStep (k t) (a+n+d+1) →
      c (n+1) = finStep (finStep (k t) d) (a+n+1) := by
    intro hn
    rw [hn,show a+n+d+1 = a+n+1+d by omega]
    exact Function.iterate_add_apply _ _ _ _
  obtain ⟨s,hst,haddr⟩ := p.address b
    ((he b le_rfl).trans_lt (finStep_lt (h.below t) h.singular _))
  have hs : k s = finStep (k t) d :=
    (finStep_strictMono_base _).injective (haddr.symm.trans (eq b (he b le_rfl)))
  refine ⟨s,hst,d,b,hs,?_,fun n hn => (eq n (he n hn)).trans
    (congrArg (fun β => finStep β (a+n+1)) hs.symm)⟩
  change Order.succ (omegaStep (k s)) = Order.succ (omegaStep (k t))
  exact congrArg Order.succ (le_antisymm
    (omegaStep_le (hs.trans_lt (finStep_lt_omegaStep _ _)) (omegaStep_singular (h.aleph t)))
    (omegaStep_le ((h.strict.monotone hst).trans_lt (lt_omegaStep _))
      (omegaStep_singular (h.aleph s))))

theorem FirstGapLadder.prefix_omission (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hn : ¬ GapAnchor k t a c)
    (hu : U.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U) (R : ℕ) :
    ∃ n ≥ R, ∃ r ≥ R, finStep (k t) (r+1) < c (n+1) ∧
      ∀ m < a+n, ¬ HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) U)
        (length (finStep (k t) (r+1))) := by
  classical
  choose g _ hg using fun m : ℕ =>
    ultra_tcf_indexed (fun j => finStep_regular (h.aleph j) m) hu
  have hcg (n : ℕ) : g (a+n) = c (n+1) :=
    unique_tcf _ (hg (a+n)) (p.stable U hu he (n+1))
  let f r := finStep (k t) (r+1)
  have hf : StrictMono f := fun _ _ hlt => finStep_strictMono _ (Nat.succ_lt_succ hlt)
  have low (m) (hm : a+R ≤ m) : f m ≤ g m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a R).trans hm)
    rw [hcg]
    exact p.lower _
  by_contra bad
  have cover (m) (hm : a+R ≤ m) (r) (hr : R ≤ r) (hl : f r ≤ g m) :
      ∃ j ≤ m, g j = f r := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a R).trans hm)
    rcases hl.eq_or_lt with h'|h'
    · exact ⟨a+n,le_rfl,h'.symm⟩
    by_contra! missing
    exact bad ⟨n,by omega,r,hr,h'.trans_eq (hcg n),
      fun j hj ht => missing _ hj.le (unique_tcf _ (hg j) ht)⟩
  obtain ⟨d,_,b,hb⟩ := prefix_translation hf low cover
  exact hn (p.anchor h (d := d) (b := b) fun n h' =>
    (hcg n).symm.trans (hb _ (h'.trans (Nat.le_add_left _ _))))

end InfinitaryCombinatorics.PCF
