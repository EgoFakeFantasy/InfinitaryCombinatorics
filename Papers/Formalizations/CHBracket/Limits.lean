import Formalizations.CHBracket.Splitting

/-!
# The limit embedding

A limit need not lie in the pruned cell. The proof uses only nested
cylinders and the finitely witnessed equalities and separations at
their successor levels.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.FusionTree
open Set Selection History
noncomputable section

variable {I C : Type} [LinearOrder I] {π : ℕ → I}
  {H : Set X} {U : Region} {d : C × C} {f : Z → Z → C} {n : ℕ}

structure Tree (π : ℕ → I) (H : Set X) (U : Region) (f : Z → Z → C) (d : C × C) where
  start : Node π H U 0
  fork : ∀ {n}, Node π H U n → Bool → Node π H U (n+1)
  step : ∀ {n} (q : Node π H U n), Step f d q (fork q)

namespace Tree
variable (T : Tree π H U f d)

def path (u : X) : ∀ n, Node π H U n
  | 0 => T.start
  | n+1 => T.fork (path u n) (u n)

theorem path_eq {u v : X} (h : Agree n u v) : T.path u n = T.path v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (h.shorten (Nat.le_succ _)),h n (Nat.lt_succ_self _)]

def sample (x : Z) (n : ℕ) : Z :=
  ((T.path x.1 n).s, (T.path x.1 n).v (clip n x.2))

theorem nested (x : Z) {n m : ℕ} (le : n ≤ m) :
    (T.path x.1 n).r ≤ (T.path x.1 m).r ∧
      (T.path x.1 n).Near (clip n x.2) (T.sample x m) := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨le_rfl,Agree.refl _ _,Agree.refl _ _⟩
  | succ m _ ih =>
    have st := T.step (T.path x.1 m)
    exact ⟨ih.1.trans (st.inc (x.1 m)),
      ih.2.1.trans ((st.first (x.1 m)).shorten ih.1),
      ih.2.2.trans ((st.tail (x.1 m) (clip (m+1) x.2)).shorten ih.1)⟩

def embed (x : Z) : Z :=
  (fun k => (T.sample x (k+1)).1 k, fun k => (T.sample x (k+1)).2 k)

/-- In particular the limit satisfies separations witnessed at positions
possibly much later than the level of their introduction. -/
theorem near (x : Z) (n : ℕ) :
    (T.path x.1 n).Near (clip n x.2) (T.embed x) := by
  have fixed (k : ℕ) (hk : k < (T.path x.1 n).r) :
      (T.sample x n).1 k = (T.sample x (k+1)).1 k ∧
      (T.sample x n).2 k = (T.sample x (k+1)).2 k := by
    rcases le_total n (k+1) with le|le
    · have h := (T.nested x le).2
      exact ⟨h.1 k hk,h.2 k hk⟩
    have h := (T.nested x le).2
    have dep : k < (T.path x.1 (k+1)).r := (T.path x.1 (k+1)).depth
    exact ⟨(h.1 k dep).symm,(h.2 k dep).symm⟩
  exact ⟨fun k hk => (fixed k hk).1,fun k hk => (fixed k hk).2⟩

theorem modulus (n : ℕ) (a b : Z) (e : Agree n a.1 b.1) (g : Agree n a.2 b.2) :
    Agree n (T.embed a).1 (T.embed b).1 ∧ Agree n (T.embed a).2 (T.embed b).2 := by
  have x := T.near a n
  have y := T.near b n
  rw [T.path_eq e,g.clip_eq] at x
  have dep := (T.path b.1 n).depth
  exact ⟨(x.1.symm.trans y.1).shorten dep,(x.2.symm.trans y.2).shorten dep⟩

theorem continuous : Continuous T.embed := by
  have l : Continuous (fun z => (T.embed z).1) :=
    continuous_of_agree fun n => ⟨n,fun a b e g => (T.modulus n a b e g).1⟩
  have r : Continuous (fun z => (T.embed z).2) :=
    continuous_of_agree fun n => ⟨n,fun a b e g => (T.modulus n a b e g).2⟩
  exact l.prodMk r

theorem fork_near (a : Z) (n : ℕ) :
    (T.fork (T.path a.1 n) (a.1 n)).Near (clip (n+1) a.2) (T.embed a) :=
  T.near a (n+1)

theorem first_iff (a b : Z) : (T.embed a).1 = (T.embed b).1 ↔ a.1 = b.1 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨n,e,diff⟩ := Agree.split ne
    have ha := (T.fork_near a n).1
    have hb := (T.fork_near b n).1
    rw [T.path_eq e,h] at ha
    obtain ⟨k,hk,hne⟩ := (T.step (T.path b.1 n)).separate
    have eq := (ha k (hk _)).trans (hb k (hk _)).symm
    cases ea : a.1 n <;> cases eb : b.1 n
    · exact diff (ea.trans eb.symm)
    · rw [ea,eb] at eq
      exact hne eq
    · rw [ea,eb] at eq
      exact hne eq.symm
    · exact diff (ea.trans eb.symm)
  intro e
  funext k
  change (T.path a.1 (k+1)).s k = (T.path b.1 (k+1)).s k
  rw [e]

theorem through_iff (a b : Z) (eq : a.1 = b.1) (i : I) :
    Through π i (T.embed a).2 (T.embed b).2 ↔ Through π i a.2 b.2 := by
  constructor
  · intro h
    by_contra bad
    have ex : ∃ n, π n ≤ i ∧ a.2 n ≠ b.2 n := by
      by_contra! all
      exact bad all
    let n := Nat.find ex
    have hi : π n ≤ i ∧ a.2 n ≠ b.2 n := Nat.find_spec ex
    have same : Same π (π n) (clip n a.2) (clip n b.2) := by
      intro j hj
      exact not_not.mp fun ne => Nat.find_min ex j.isLt ⟨hj.trans hi.1,ne⟩
    obtain ⟨k,hk,ek,ne⟩ := (T.step (T.path b.1 n)).apart (b.1 n)
      (clip (n+1) a.2) (clip (n+1) b.2) same hi.2
    have ha := (T.fork_near a n).2
    rw [eq] at ha
    exact ne ((ha k hk).trans ((h _ (ek.le.trans hi.1)).trans
      ((T.fork_near b n).2 k hk).symm))
  intro h k hk
  change (T.path a.1 (k+1)).v (clip (k+1) a.2) k =
    (T.path b.1 (k+1)).v (clip (k+1) b.2) k
  rw [eq]
  exact (T.path b.1 (k+1)).respect _ _ i (fun _ l => h _ l) k hk

theorem iterated : Iterated π T.embed :=
  ⟨T.continuous,T.first_iff,T.through_iff⟩

theorem oriented {a b : Z} (e : Agree n a.1 b.1) (hist : Agree n a.2 b.2)
    (left : a.1 n = false) (right : b.1 n = true) :
    (f (T.embed a) (T.embed b), f (T.embed b) (T.embed a)) = d := by
  have ha := T.fork_near a n
  have hb := T.fork_near b n
  rw [T.path_eq e,left] at ha
  rw [right] at hb
  exact (T.step (T.path b.1 n)).color (clip (n+1) a.2) (clip (n+1) b.2)
    _ _ hist.clip_eq ha hb

theorem bound {a b : Z} (h : Match a b) :
    f (T.embed a) (T.embed b) = d.1 ∨ f (T.embed a) (T.embed b) = d.2 := by
  obtain ⟨n,e,ne,hist⟩ := h
  cases ha : a.1 n <;> cases hb : b.1 n
  · exact (ne (ha.trans hb.symm)).elim
  · exact Or.inl (congrArg Prod.fst (T.oriented e hist ha hb))
  · exact Or.inr (congrArg Prod.snd (T.oriented e.symm hist.symm hb ha))
  · exact (ne (ha.trans hb.symm)).elim

end Tree

/-- Equation (7) on every matching pair of histories. -/
theorem two_colors [WellFoundedLT I] [Countable I] (fair : Fair π) [Finite C]
    (read : Reads f) :
    ∃ (J : Z → Z) (d : C × C), Iterated π J ∧
      ∀ a b, Match a b → f (J a) (J b) = d.1 ∨ f (J a) (J b) = d.2 := by
  obtain ⟨U,d,H,ne,split,un⟩ := uniform fair f
  choose B ok using fun (n : ℕ) (q : Node π H U n) => next read un split q
  let T : Tree π H U f d := ⟨(root π ne U).some,fun {_} q => B _ q,fun q => ok _ q⟩
  exact ⟨T.embed,d,T.iterated,fun _ _ h => T.bound h⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.FusionTree
