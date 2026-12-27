import Formalizations.MeetingMADNegative.TreeBudget

namespace Formalizations.MeetingMADNegative
open Filter
open scoped ENNReal BigOperators

theorem Reach.trans_same {S : Node → Set Packet} {root t u : Node}
    (h : Reach S root t) (h' : Reach S t u) : Reach S root u := by
  induction h' with
  | root => exact h
  | next hv hQ ih => exact Reach.next ih hQ
theorem Reach.extend_path {S : Node → Set Packet} {root t : Node}
    (h : Reach S root t) {p : List Packet} (hp : ValidPath S t p) :
    Reach S root (t++p) := by
  induction p generalizing t with
  | nil => simpa using h
  | cons Q q ih =>
      have ht := ih (Reach.next h hp.1) hp.2
      simpa [child,List.append_assoc] using ht

theorem Reach.path {S : Node → Set Packet} {root t : Node}
    (h : Reach S root t) : ∃ p, t = root++p ∧ ValidPath S root p := by
  induction h with
  | root => exact ⟨[],by simp,trivial⟩
  | @next t Q ht hQ ih =>
      obtain ⟨p,rfl,hp⟩ := ih
      exact ⟨p++[Q],by simp [child,List.append_assoc],
        (validPath_append _ _).mpr ⟨hp,hQ,trivial⟩⟩

theorem ValidPath.restrict {S S' : Node → Set Packet} {root t : Node}
    (h : Reach S' root t) (hsub : ∀ u, Reach S' root u → S' u ⊆ S u)
    {p : List Packet} (hp : ValidPath S' t p) :
    ValidPath S t p := by
  induction p generalizing t with
  | nil => trivial
  | cons Q q ih =>
      exact ⟨hsub t h hp.1,ih (Reach.next h hp.1) hp.2⟩

def appendBranch (p : List Packet) (b : ℕ → Packet) (n : ℕ) : Packet :=
  if h : n < p.length then p[n] else b (n-p.length)

theorem appendBranch_prefix (p : List Packet) (b : ℕ → Packet) (n : ℕ) :
    branchPrefix (appendBranch p b) (p.length+n) = p++branchPrefix b n := by
  apply List.ext_getElem
  · simp [branchPrefix]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    change appendBranch p b i = (p++branchPrefix b n)[i]
    by_cases h : i < p.length
    · rw [List.getElem_append_left h]
      exact dite_eq_left h
    · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      unfold appendBranch
      rw [dite_eq_right h,List.getElem_ofFn]

theorem appendBranch_valid {S : Node → Set Packet} {root : Node}
    {p : List Packet} {b : ℕ → Packet}
    (hp : ValidPath S root p) (hb : IsPacketBranch S (root++p) b) :
    IsPacketBranch S root (appendBranch p b) := by
  intro n
  have hlong : ValidPath S root (branchPrefix (appendBranch p b) (p.length+n)) := by
    rw [appendBranch_prefix]
    exact (validPath_append _ _).mpr ⟨hp,hb n⟩
  exact hlong.mono_prefix (branchPrefix_prefix _ (Nat.le_add_left n p.length))

theorem branchCost_tail_le (c : Node → ℝ≥0∞) (root : Node)
    (p : List Packet) (b : ℕ → Packet) :
    branchCost c (root++p) b ≤ branchCost c root (appendBranch p b) := by
  unfold branchCost
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  rw [← pathCost_prefix]
  have h := finite_path_cost_le c root (appendBranch p b) (p.length+n)
  rw [appendBranch_prefix,pathCost_append] at h
  exact (le_add_of_nonneg_left bot_le).trans h

/-- A genuine rich packet condition with its exact minimum budget at
each reachable node and the all-branch summability requirement. The
parameter k may depend on the physical stem (normally k_|t|). -/
structure BudgetTree (U : Ultrafilter ℕ) (E : Set (Set ℕ)) (k : Node → ℕ) (w : Node → ℝ≥0∞) where
  stem : Node
  succ : Node → Set Packet
  minBudget : Node → ℕ
  arity : ∀ t, Reach succ stem t → ∀ Q ∈ succ t, Q.card = k t
  localRich : ∀ t, Reach succ stem t → MinRichAt U E (k t) (minBudget t) (succ t)
  branchFinite : ∀ b, IsPacketBranch succ stem b →
    branchCost (fun t => (minBudget t : ℝ≥0∞) * w t) stem b < ⊤

noncomputable def BudgetTree.cost {U E k w} (T : BudgetTree U E k w) (t : Node) : ℝ≥0∞ :=
  (T.minBudget t : ℝ≥0∞) * w t

def BudgetTree.Stronger {U E k w} (Q T : BudgetTree U E k w) : Prop :=
  Reach T.succ T.stem Q.stem ∧
    ∀ t, Reach Q.succ Q.stem t → Q.succ t ⊆ T.succ t

theorem BudgetTree.Stronger.reach {U E k w} {Q T : BudgetTree U E k w}
    (h : Q.Stronger T) {t} (ht : Reach Q.succ Q.stem t) :
    Reach T.succ T.stem t := by
  induction ht with
  | root => exact h.1
  | next ht hQ ih => exact Reach.next ih (h.2 _ ht hQ)

theorem BudgetTree.Stronger.trans {U E k w} {P Q T : BudgetTree U E k w}
    (h : P.Stronger Q) (h' : Q.Stronger T) : P.Stronger T :=
  ⟨h'.reach h.1,fun t ht => (h.2 t ht).trans (h'.2 t (h.reach ht))⟩

/-- Actual stem restriction, with all original successor sets retained. -/
def BudgetTree.restrictStem {U E k w} (T : BudgetTree U E k w) (t : Node)
    (ht : Reach T.succ T.stem t) : BudgetTree U E k w where
  stem := t
  succ := T.succ
  minBudget := T.minBudget
  arity u hu Q hQ := T.arity u (ht.trans_same hu) Q hQ
  localRich u hu := T.localRich u (ht.trans_same hu)
  branchFinite b hb := by
    obtain ⟨p,he,hp⟩ := ht.path
    have hb' : IsPacketBranch T.succ (T.stem++p) b := he ▸ hb
    have hfin := T.branchFinite (appendBranch p b) (appendBranch_valid hp hb')
    exact lt_of_le_of_lt (he.symm ▸ branchCost_tail_le T.cost T.stem p b) hfin

theorem BudgetTree.restrictStem_stronger {U E k w} (T : BudgetTree U E k w)
    (t : Node) (ht : Reach T.succ T.stem t) :
    (T.restrictStem t ht).Stronger T := ⟨ht,fun _ _ => Set.Subset.rfl⟩

/-- Pure pruning with same minimum costs, preserving every actual branch
budget and not just the original tree's richness. -/
def BudgetTree.sameBudgetPrune {U E k w} (T : BudgetTree U E k w)
    (S' : Node → Set Packet) (sub : ∀ t, S' t ⊆ T.succ t)
    (same : ∀ t, Reach S' T.stem t →
      MinRichAt U E (k t) (T.minBudget t) (S' t)) : BudgetTree U E k w where
  stem := T.stem
  succ := S'
  minBudget := T.minBudget
  arity t ht Q hQ := T.arity t (ht.mono sub) Q (sub t hQ)
  localRich := same
  branchFinite b hb := T.branchFinite b (fun n =>
    (hb n).restrict Reach.root (fun t _ => sub t))

theorem BudgetTree.sameBudgetPrune_stronger {U E k w} (T : BudgetTree U E k w)
    (S' : Node → Set Packet) (sub : ∀ t, S' t ⊆ T.succ t)
    (same : ∀ t, Reach S' T.stem t →
      MinRichAt U E (k t) (T.minBudget t) (S' t)) :
    (T.sameBudgetPrune S' sub same).Stronger T := ⟨Reach.root,fun t _ => sub t⟩

def BudgetTree.UniformBudget {U E k w} (T : BudgetTree U E k w) (ε : ℝ≥0∞) : Prop :=
  ∀ b, IsPacketBranch T.succ T.stem b → branchCost T.cost T.stem b ≤ ε

/-- Uniform-tail stem restriction for actual conditions. -/
theorem BudgetTree.uniform_restriction {U E k w}
    (T : BudgetTree U E k w) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ t, ∃ ht : Reach T.succ T.stem t,
      (T.restrictStem t ht).UniformBudget ε := by
  obtain ⟨p,hp,hunif⟩ := uniform_tail_budget T.succ T.cost T.stem ε he T.branchFinite
  exact ⟨T.stem++p,Reach.extend_path Reach.root hp,hunif⟩

/-- The exact stop statement, with an actual pure stronger subtree of
uniform budget, inside the given dense class. -/
def BudgetTree.Stop {U E k w} (T : BudgetTree U E k w)
    (D : BudgetTree U E k w → Prop) (ε : ℝ≥0∞) (t : Node) : Prop :=
  ∃ Q : BudgetTree U E k w,
    Q.stem = t ∧ Q.Stronger T ∧ D Q ∧ Q.UniformBudget ε

/-- Every actual dense, downward-closed class admits an intrinsic
well-founded same-budget stopping front, with genuine uniform-budget
pure subtrees at its leaves. -/
theorem BudgetTree.dense_front {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (T : BudgetTree U E k w) (D : BudgetTree U E k w → Prop)
    (dense : ∀ P, ∃ Q, Q.Stronger P ∧ D Q)
    (downward : ∀ P Q, Q.Stronger P → D P → D Q)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    Nonempty (FrontWitness U E k T.minBudget T.succ (T.Stop D ε) T.stem) := by
  apply front_of_same_budget_density U hu hs E k T.minBudget T.succ
    (T.Stop D ε) T.stem T.localRich
  intro S' hsub hsame
  let P := T.sameBudgetPrune S' hsub hsame
  have hP : P.Stronger T := T.sameBudgetPrune_stronger S' hsub hsame
  obtain ⟨Q,hQP,hDQ⟩ := dense P
  obtain ⟨t,ht,huniform⟩ := Q.uniform_restriction he
  let Q' := Q.restrictStem t ht
  have hQQ : Q'.Stronger Q := Q.restrictStem_stronger t ht
  have hQ'P := hQQ.trans hQP
  have hQ'T := hQ'P.trans hP
  exact ⟨t,hQ'P.1,Q',rfl,hQ'T,downward Q Q' hQQ hDQ,huniform⟩

#print axioms BudgetTree.restrictStem
#print axioms BudgetTree.sameBudgetPrune
#print axioms BudgetTree.uniform_restriction
#print axioms BudgetTree.dense_front

end Formalizations.MeetingMADNegative




