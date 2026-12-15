import InfinitaryCombinatorics.MAD.FiniteSquare
import InfinitaryCombinatorics.Filters.Points

/-!
# Laflamme's game on an ideal

Laflamme, arXiv:math/9501209, Theorem 2.16, and
Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936,
Propositions 11–12. In L(J), I plays small sets and II responds with
finite sets (possibly empty) disjoint from the current move. II wins iff
the union of the responses is positive.

Strategies remember the entire opposing history, newest move first.
A player's own earlier choices are recovered recursively from that history;
this is not a tactical or Markov restriction. Follow Theorem 2.16(1) for signs:
a *positive* pseudointersection for every countable dual family excludes I
winning, whereas a reduction of the Fubini square makes I win.
-/

namespace InfinitaryCombinatorics.SetIdeal.Laflamme
open Set
variable {J : SetIdeal ℕ}

abbrev Move (J : SetIdeal ℕ) := {a : Set ℕ // J.Small (· ∈ a)}

/-- The history of the first `n` moves, in reverse chronological order. -/
def past {X : Type} (x : ℕ → X) : ℕ → List X
  | 0 => []
  | n+1 => x n :: past x n

theorem past_length {X : Type} (x : ℕ → X) (n : ℕ) :
    (past x n).length = n := by induction n <;> simp_all [past]

/-- An arbitrary strategy for I forces a small union against every legal play. -/
def FirstWins (J : SetIdeal ℕ) : Prop :=
  ∃ f : List (Finset ℕ) → Move J, ∀ y : ℕ → Finset ℕ,
    (∀ n, Disjoint (y n : Set ℕ) (f (past y n)).val) →
      J.Small (· ∈ (⋃ n, (y n : Set ℕ)))

/-- The response is legal for every move at every history. -/
def SecondWins (J : SetIdeal ℕ) : Prop :=
  ∃ g : List (Move J) → Move J → Finset ℕ,
    (∀ h a, Disjoint (g h a : Set ℕ) a.val) ∧
    ∀ x : ℕ → Move J, Positive J (⋃ n, (g (past x n) (x n) : Set ℕ))

def Determined (J : SetIdeal ℕ) : Prop := FirstWins J ∨ SecondWins J

/-- The strategy for I can be made independent of the replies. -/
theorem first_of_not_weakP (hn : ¬ WeakPIdeal J) : FirstWins J := by
  classical
  unfold WeakPIdeal at hn
  push Not at hn
  obtain ⟨r,hr,hbad⟩ := hn
  have hU (n : ℕ) : J.Small (· ∈ {x | r x ≤ n}) := by
    induction n with
    | zero => simpa using hr 0
    | succ n ih =>
      exact J.subset_small (J.union_small ih (hr (n + 1))) (fun x hx =>
        show r x ≤ n ∨ r x = n+1 from (show r x ≤ n+1 from hx).lt_or_eq.imp_left
          Nat.le_of_lt_succ)
  refine ⟨fun h => ⟨_,hU h.length⟩, ?_⟩
  · intro y hy
    by_contra hp
    obtain ⟨i,hi⟩ := hbad _ hp
    apply hi
    refine ((finite_Iio i).biUnion (fun k _ => (y k).finite_toSet)).subset ?_
    rintro x ⟨hx,hxi⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨n,show n < i from lt_of_not_ge fun hil => ?_,hn⟩
    apply Set.disjoint_left.mp (hy n) hn
    change r x ≤ (past y n).length
    simpa [past_length,hxi] using hil

/-- A positive pseudointersection for the complements of all the moves
in an arbitrary countable list. The singleton padding makes a partition. -/
theorem pseudointersection {ι : Type} [Countable ι] [Nonempty ι]
    (hj : Admissible J) (hw : WeakPIdeal J) (f : ι → Move J) :
    ∃ c : Set ℕ, Positive J c ∧ ∀ l, (c ∩ (f l).val).Finite := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let U (n : ℕ) := (f (e n)).val ∪ {n}
  have cover (x : ℕ) : ∃ n, x ∈ U n := ⟨x,Or.inr rfl⟩
  let r (x : ℕ) := Nat.find (cover x)
  obtain ⟨c,hc,hfin⟩ := hw r (fun n =>
    J.subset_small (J.union_small (f (e n)).property (hj.2 n)) (by
      intro x hx
      change r x = n at hx
      rw [← hx]
      exact Nat.find_spec (cover x)))
  refine ⟨c,hc,fun l => ?_⟩
  obtain ⟨n,rfl⟩ := he l
  refine ((finite_Iic n).biUnion (fun k _ => hfin k)).subset ?_
  exact fun x hx => mem_iUnion₂.mpr ⟨r x,
    Nat.find_min' (cover x) (Or.inl hx.2),hx.1,rfl⟩

/-- The dual weak P-filter definition in Theorem 2.16(1). -/
theorem weakP_iff (hj : Admissible J) :
    WeakPIdeal J ↔ ∀ u : ℕ → Set ℕ, (∀ n, J.Small (· ∈ u n)ᶜ) →
      ∃ c, Positive J c ∧ ∀ n, (c \ u n).Finite := by
  constructor
  · intro hw u hu
    obtain ⟨c,hc,h⟩ := pseudointersection hj hw (fun n => ⟨(u n)ᶜ,hu n⟩)
    exact ⟨c,hc,fun n => h n⟩
  · intro h r hr
    obtain ⟨c,hc,hc'⟩ := h (fun n => {x | r x = n}ᶜ) (fun n =>
      J.subset_small (hr n) (fun _ hy => Classical.byContradiction fun hn => hy hn))
    exact ⟨c,hc,fun n => (hc' n).subset fun x hx =>
      ⟨hx.1,fun h' => h' hx.2⟩⟩

/-- Two simultaneous plays against one strategy. At each half-step collect
the still accessible part of the other player's obstruction, and try the current
integer. A missed point can never become blocked on both sides. -/
theorem not_first_of_weakP (hj : Admissible J) (hw : WeakPIdeal J) :
    ¬ FirstWins J := by
  classical
  rintro ⟨f,hf⟩
  obtain ⟨c,hc,hfin⟩ := pseudointersection hj hw f
  let pick (n : ℕ) (l k : List (Finset ℕ)) :=
    (show (insert n (c ∩ (f k).val) \ (f l).val).Finite from
      ((hfin k).insert n).diff).toFinset
  have mem (n : ℕ) (l k : List (Finset ℕ)) (x : ℕ) :
      x ∈ pick n l k ↔ (x = n ∨ x ∈ c ∩ (f k).val) ∧ x ∉ (f l).val := by
    simp [pick,Set.mem_diff,Set.mem_insert_iff,Set.mem_inter_iff]
  let step (n : ℕ) (p : List (Finset ℕ) × List (Finset ℕ)) :=
    let l' := pick n p.1 p.2 :: p.1
    (l',pick n p.2 l' :: p.2)
  let q (n : ℕ) := Nat.rec (motive := fun _ => List (Finset ℕ) × List (Finset ℕ))
    ([],[]) step n
  let a (n : ℕ) := pick n (q n).1 (q n).2
  let b (n : ℕ) := pick n (q n).2 (q (n+1)).1
  have histories (n : ℕ) : past a n = (q n).1 ∧ past b n = (q n).2 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [past,past,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  have ha := hf a fun n => by
    rw [(histories n).1]
    exact Set.disjoint_left.mpr fun x hx => ((mem n (q n).1 (q n).2 x).mp hx).2
  have hb := hf b fun n => by
    rw [(histories n).2]
    exact Set.disjoint_left.mpr fun x hx => ((mem n (q n).2 (q (n+1)).1 x).mp hx).2
  apply hc
  refine J.subset_small (J.union_small (f []).property (J.union_small ha hb)) ?_
  intro x hx
  by_contra hn
  have h₀ : x ∉ (f []).val := fun h => hn (Or.inl h)
  have h₁ (n : ℕ) : x ∉ a n := fun h =>
    hn (Or.inr (Or.inl (mem_iUnion.mpr ⟨n,h⟩)))
  have h₂ (n : ℕ) : x ∉ b n := fun h =>
    hn (Or.inr (Or.inr (mem_iUnion.mpr ⟨n,h⟩)))
  have free (n : ℕ) : x ∉ (f (q n).1).val ∨ x ∉ (f (q n).2).val := by
    induction n with
    | zero => exact Or.inl h₀
    | succ n ih =>
      left
      intro h
      have h' : x ∉ (f (q n).2).val := by
        intro hx'
        exact h₁ n ((mem n (q n).1 (q n).2 x).mpr
          ⟨Or.inr ⟨hx,hx'⟩,ih.resolve_right (not_not.mpr hx')⟩)
      exact h₂ n ((mem n (q n).2 (q (n+1)).1 x).mpr ⟨Or.inr ⟨hx,h⟩,h'⟩)
  rcases free x with hl | hr
  · exact h₁ x ((mem x (q x).1 (q x).2 x).mpr ⟨Or.inl rfl,hl⟩)
  · exact h₂ x ((mem x (q x).2 (q (x+1)).1 x).mpr ⟨Or.inl rfl,hr⟩)

theorem first_iff_not_weakP (hj : Admissible J) :
    FirstWins J ↔ ¬ WeakPIdeal J :=
  ⟨fun h hw => not_first_of_weakP hj hw h,first_of_not_weakP⟩

theorem first_iff_finiteSquare (hj : Admissible J) :
    FirstWins J ↔ Katetov finiteSquare J := by
  rw [first_iff_not_weakP hj,weakP_iff_not_finiteSquare hj.1,not_not]

/-- Positive branch form in BGHR Proposition 11(1)(b).
As for (c), this is the *absence* of a winning strategy for I.
Finite prefixes are written in reverse order, as in the game. -/
def PositiveBranch (J : SetIdeal ℕ) : Prop :=
  ∀ F : List ℕ → Set ℕ, (∀ t, J.Small (· ∈ F t)ᶜ) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ Positive J (⋃ n, F (past f n) ∩ Iio (f n))

private def bound (s : Finset ℕ) (t : List ℕ) : ℕ :=
  max (s.sup id) (t.headD 0) + 1

private def code : List (Finset ℕ) → List ℕ
  | [] => []
  | s :: t => bound s (code t) :: code t

/-- Code a legal reply by a strict bound on all its elements. -/
theorem branch_of_no_first (hn : ¬ FirstWins J) : PositiveBranch J := by
  classical
  intro F hF
  let g : List (Finset ℕ) → Move J := fun t => ⟨(F (code t))ᶜ,hF (code t)⟩
  have play : ∃ y : ℕ → Finset ℕ,
      (∀ n, Disjoint (y n : Set ℕ) (g (past y n)).val) ∧
      Positive J (⋃ n, (y n : Set ℕ)) := by
    by_contra no
    exact hn ⟨g,fun y h => Classical.byContradiction fun p => no ⟨y,h,p⟩⟩
  obtain ⟨y,hy,p⟩ := play
  let f (n) := bound (y n) (code (past y n))
  have e (n) : past f n = code (past y n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [past,past,ih]; rfl
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => ?_),fun k => p (J.subset_small k ?_)⟩
  · change f n < max ((y (n+1)).sup id) (f n) + 1
    exact Nat.lt_succ_of_le (le_max_right _ (f n))
  intro x hx
  obtain ⟨n,h⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n,?_,Nat.lt_succ_of_le ?_⟩
  · rw [e]
    exact Classical.byContradiction fun j => Set.disjoint_left.mp (hy n) h j
  exact (show x ≤ (y n).sup id from Finset.le_sup (f := id) h).trans (le_max_left _ _)

/-- Conversely a branch through the tree of finite intersections
gives an actual positive pseudointersection of every dual sequence. -/
theorem weakP_of_branch (hj : Admissible J) (h : PositiveBranch J) : WeakPIdeal J := by
  apply (weakP_iff hj).mpr
  intro u hu
  let F (t : List ℕ) := ⋂ i ≤ t.length, u i
  have small (t) : J.Small (· ∈ F t)ᶜ := by
    have aux (n : ℕ) : J.Small (· ∈ (⋂ i ≤ n, u i))ᶜ := by
      induction n with
      | zero =>
        apply J.subset_small (hu 0)
        exact fun x hx hx' => hx (mem_iInter₂.mpr fun i l => (Nat.eq_zero_of_le_zero l).symm ▸ hx')
      | succ n ih =>
        apply J.subset_small (J.union_small ih (hu (n+1)))
        intro x hx
        by_cases e : x ∈ u (n+1)
        · refine Or.inl (fun hi => hx (mem_iInter₂.mpr ?_))
          intro i l
          rcases l.lt_or_eq with r|r
          · exact mem_iInter₂.mp hi i (Nat.le_of_lt_succ r)
          exact r.symm ▸ e
        exact Or.inr e
    exact aux _
  obtain ⟨f,_,hp⟩ := h F small
  refine ⟨_,hp,fun i => ((finite_Iio i).biUnion
    (t := fun n => Iio (f n)) (fun n _ => finite_Iio _)).subset ?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨n,h1,h2⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨n,show n < i from lt_of_not_ge fun l => hx'
    (mem_iInter₂.mp h1 i (by simpa only [past_length] using l)),h2⟩

theorem branch_iff_no_first (hj : Admissible J) : PositiveBranch J ↔ ¬ FirstWins J :=
  ⟨fun h => not_first_of_weakP hj (weakP_of_branch hj h),branch_of_no_first⟩

end InfinitaryCombinatorics.SetIdeal.Laflamme
