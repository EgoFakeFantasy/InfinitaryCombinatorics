import InfinitaryCombinatorics.Forcing.MillerCutoffs
import InfinitaryCombinatorics.Forcing.IdealEscape

/-!
# Two tests at each Miller node

The false row asks for one occupied extension, provided there is any.
The true row asks for a cutoff on occupied children, provided there
is a cutoff. The latter proviso is essential: a priori the downward
closure of the new infinite set need not be finitely branching.
-/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set IdealEscape

variable {B : Type} [CompleteBooleanAlgebra B] {p : B}

/-- Boolean value for a hit in the cone above the given node. -/
noncomputable def occurrence (w : List ℕ → B) (t : List ℕ) : B :=
  ⨆ s, ⨆ _ : t <:+ s, w s

/-- Test whether an occupied extension has code i. -/
noncomputable def sampleTest (w : List ℕ → B) (j : List ℕ → ℕ)
    (t : List ℕ) (i : ℕ) : B := ⨆ s, ⨆ _ : t <:+ s, ⨆ _ : j s = i, w s

noncomputable def stops (w : List ℕ → B) (t : List ℕ) (k : ℕ) : B :=
  ⨅ i ≥ k, (occurrence w (i :: t))ᶜ

noncomputable def tasks (w : List ℕ → B) (j : List ℕ → ℕ)
    (x : Bool × List ℕ) (k : ℕ) : B :=
  if x.1 then stops w x.2 k else sampleTest w j x.2 k

theorem occurrence_eq (w : List ℕ → B) (j : List ℕ → ℕ) (t : List ℕ) :
    occurrence w t = ⨆ i, sampleTest w j t i := by
  apply le_antisymm
  · exact iSup_le fun s => iSup_le fun l =>
      le_iSup_of_le (j s) (le_iSup_of_le s (le_iSup_of_le l (le_iSup_of_le rfl le_rfl)))
  exact iSup_le fun _ => iSup_le fun s => iSup_le fun l => iSup_le fun _ =>
    le_iSup_of_le s (le_iSup_of_le l le_rfl)

theorem occurrence_anti (w : List ℕ → B) {s t : List ℕ} (l : s <:+ t) :
    occurrence w t ≤ occurrence w s :=
  iSup_le fun u => iSup_le fun h => le_iSup_of_le u (le_iSup_of_le (l.trans h) le_rfl)

theorem truncated_hit {r q : B} (rq : r ≤ q) {R : ℕ → B} {k : ℕ}
    (cut : q ⊓ (⨆ i, R i) ≤ ⨆ i ≤ k, R i) (hit : r ⊓ (⨆ i, R i) ≠ ⊥) :
    ∃ i ≤ k, r ⊓ R i ≠ ⊥ := by
  have ne : r ⊓ (⨆ i ≤ k, R i) ≠ ⊥ := fun e => hit
    (bot_unique ((le_inf inf_le_left ((inf_le_inf_right _ rq).trans cut)).trans_eq e))
  obtain ⟨i,hi⟩ := positive_inf_join ne
  obtain ⟨le,h⟩ := positive_inf_join hi
  exact ⟨i,le,h⟩

/-- If every test admits a finite cutoff below q, the sampled children
of all bounded nodes have a single finite bound after one refinement.
This bound is not yet one of the old test cutoffs. -/
theorem bound_children {w : List ℕ → B} (hw : Witness trace p w)
    {j : List ℕ → ℕ} (hj : Function.Injective j)
    {q : B} (qp : q ≤ p) (pos : q ≠ ⊥) {h : Bool × List ℕ → ℕ}
    (cut : ∀ x, q ⊓ (⨆ k, tasks w j x k) ≤ ⨆ k ≤ h x, tasks w j x k) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ M : ℕ, ∀ t ∈ boundedNodes (fun t => h (true,t)),
      ∀ i : ℕ, r ⊓ occurrence w (i :: t) ≠ ⊥ → i ≤ M := by
  let b (t : List ℕ) := h (true,t)
  let K (t : List ℕ) : Set (List ℕ) := j ⁻¹' Iic (h (false,t))
  have fin (t : List ℕ) : (K t).Finite := (finite_le_nat _).preimage hj.injOn
  obtain ⟨r,rq,rn,u,fu,out⟩ := (hw _ (childSamples_small b fin)).2 q qp pos
  obtain ⟨M,hM⟩ := (fu.biUnion fun s _ => s.toFinset.finite_toSet).bddAbove
  refine ⟨r,rq,rn,M,fun t ht i hit => ?_⟩
  rw [occurrence_eq w j] at hit
  have ct : q ⊓ (⨆ k, sampleTest w j (i :: t) k) ≤
      ⨆ k ≤ h (false,i :: t), sampleTest w j (i :: t) k := cut (false,i :: t)
  obtain ⟨k,le,hk⟩ := truncated_hit rq ct hit
  obtain ⟨s,hs⟩ := positive_inf_join hk
  obtain ⟨l,hl⟩ := positive_inf_join hs
  obtain ⟨e,he⟩ := positive_inf_join hl
  have mem : s ∈ u := by
    by_contra miss
    exact he (out s ⟨t,ht,i,l,e.le.trans le⟩ miss)
  refine hM (mem_iUnion₂.mpr ⟨s,mem,?_⟩)
  obtain ⟨a,rfl⟩ := l
  simp

end InfinitaryCombinatorics.Forcing.MadMiller
