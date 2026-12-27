import Formalizations.CHBracket.ExtendThread

/-!
# Fusion along a coherent sequence of Boolean values

At the nth step the support is confined to the nth cut. This keeps
future coordinates free until their part of the thread is processed.
The index set of cuts need not be the support of a condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

theorem advance_forever [WellFoundedLT Λ] (P : ℕ → Full D → Prop)
    (start : P 0 p)
    (next : ∀ n q, P n q → ∀ S : Finset Λ, ↑S ⊆ q.supp →
      ∃ r, Pure (S,n) q r ∧ P (n+1) r) :
    ∃ r : Full D, ∀ i, ∃ q, P i q ∧ r ≤ q := by
  have chooseStep (g : Guard Λ) (q : Full D) :
      ∃ r, Pure g q r ∧ (P g.2 q → ↑g.1 ⊆ q.supp → P (g.2+1) r) := by
    by_cases h : P g.2 q ∧ ↑g.1 ⊆ q.supp
    · obtain ⟨r,u,v⟩ := next _ _ h.1 _ h.2
      exact ⟨r,u,fun _ _ => v⟩
    exact ⟨q,.refl _ _,fun e f => (h ⟨e,f⟩).elim⟩
  choose step keep advance using chooseStep
  obtain ⟨a,B,a0,b0,acc,each⟩ := runs p ∅ step
  let g (n : ℕ) : Guard Λ := (B (n+1) n,n)
  have pure (n) : Pure (g n) (a n) (a (n+1)) := by rw [each]; exact keep _ _
  have good (n) : P n (a n) ∧ ∀ m, ↑(B n m) ⊆ (a n).supp := by
    induction n with
    | zero => simpa only [a0,b0,Finset.coe_empty,empty_subset,implies_true,and_true] using start
    | succ n ih =>
      have incl (m) : ↑(B (n+1) m) ⊆ (a n).supp := by
        rw [acc]
        intro i h
        rcases Finset.mem_union.mp h with e|e
        · exact ih.2 m e
        · exact ((a n).in_list.mp e).choose
      refine ⟨?_,fun m => (incl m).trans (Extends.supp (pure n).sub)⟩
      rw [each]
      exact advance (g n) _ ih.1 (incl n)
  have desc : Antitone a := antitone_nat_of_succ_le fun n => (pure n).sub
  have protect (v : Λ) (m : ℕ) : ∃ q, ∀ᶠ i in atTop, Pure ({v},m) q (a i) := by
    by_cases h : ∃ i, v ∈ (a i).supp
    · obtain ⟨i,hi⟩ := h
      obtain ⟨k,hk⟩ := (a i).listed hi
      let j := max (max i k) m
      have grow (r l) : B r l ⊆ B (r+1) l := by rw [acc]; exact Finset.subset_union_left
      have past (l) (hl : j ≤ l) : Pure ({v},m) (a l) (a (l+1)) := by
        refine (pure l).reduce (Finset.singleton_subset_iff.mpr ?_) ((le_max_right _ _).trans hl)
        have il : i ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
        have kl : k ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
        have mem : v ∈ B (i+1) l := by
          rw [acc]
          exact Finset.mem_union_right _ ((a i).lists kl hk)
        exact (monotone_nat_of_le_succ (fun r => grow r l) (Nat.succ_le_succ il)) mem
      refine ⟨a j,(eventually_ge_atTop j).mono fun l hl => ?_⟩
      induction l, hl using Nat.le_induction with
      | base => exact Pure.refl _ _
      | succ l h ih => exact ih.trans (past l h)
    push Not at h
    refine ⟨⊤,Eventually.of_forall fun i => ⟨le_top,fun x l hl => ?_⟩⟩
    obtain rfl := Finset.mem_singleton.mp hl
    rw [pull_fixed _ (h i)]
  let E : Sequence ℕ D := ⟨a,desc,protect⟩
  exact ⟨E.fusion,fun i => ⟨a i,(good i).1,E.fusion_le i⟩⟩

theorem continue_thread [OrderBot Λ] [WellFoundedLT Λ] (f : ℕ → WithTop Λ)
    (inc : Monotone f) (v : ∀ n, Completion (Plan D (f n)))
    (p : Plan D (f 0)) (e : cone p ≤ v 0)
    (agree : ∀ n, project ((system D).incl (inc (Nat.le_succ n))) (v (n+1)) = v n) :
    ∃ r : Full D, r.cut (f 0) ≤ p ∧ ∀ n, cone (r.cut (f n)) ≤ v n := by
  let P (n : ℕ) (q : Full D) := BeforeCut (f n) q ∧ cone (q.cut (f n)) ≤ v n ∧ q.cut (f 0) ≤ p
  have start : P 0 (p.cut ⊤) := ⟨before_top p,by rw [resume_cut]; exact ⟨e,le_rfl⟩⟩
  have next (n) (q : Full D) (h : P n q) (S : Finset Λ) (used : ↑S ⊆ q.supp) :
      ∃ r, Pure (S,n) q r ∧ P (n+1) r := by
    obtain ⟨r,pr,a,m⟩ := extend_thread (inc (Nat.le_succ n)) (h.2.1.trans_eq (agree n).symm) h.1 used n
    exact ⟨r,pr,a,m,(cut_mono pr.sub _).trans h.2.2⟩
  obtain ⟨r,hr⟩ := advance_forever P start next
  obtain ⟨w,h₀,l₀⟩ := hr 0
  refine ⟨r,(cut_mono l₀ _).trans h₀.2.2,fun n => ?_⟩
  obtain ⟨q,ok,l⟩ := hr n
  exact (cone_mono (cut_mono l _)).trans ok.2.1

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
