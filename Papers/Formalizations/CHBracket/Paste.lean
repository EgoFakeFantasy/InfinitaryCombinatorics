import Formalizations.CHBracket.Join

/-!
# Pasting one arbitrary extension, or two separated ones

The same induction works for any list whose nontrivial requests lie
on distinct first-coordinate faces. All other branches absorb a new
common prefix and retain the full protected suffix.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {n : ℕ} {S : Finset Λ}
abbrev Assignment (S : Finset Λ) (n : ℕ) := ↥S → Word n

def stamp (S : Finset Λ) (u : Λ → Word n) : Assignment S n := fun i => u i

def full (a : Assignment S n) (i : Λ) : Word n :=
  if e : i ∈ S then a ⟨i,e⟩ else default

@[simp] theorem stamp_full (a : Assignment S n) : stamp S (full a) = a := by
  funext i
  exact dite_eq_left i.property

omit [LinearOrder Λ] in
theorem stamp_eq {u v : Λ → Word n} (e : ∀ i ∈ S, u i = v i) : stamp S u = stamp S v :=
  funext fun i => e i i.property

def Apart [OrderBot Λ] (a b : Assignment S n) : Prop := ∃ h : ⊥ ∈ S, a ⟨⊥,h⟩ ≠ b ⟨⊥,h⟩

namespace Plan

def face (S : Finset Λ) (a : Assignment S n) (p : Full D) : Full D :=
  p.part S (full a)

@[simp] theorem face_stamp (p : Full D) (u : Λ → Word n) :
    face S (stamp S u) p = p.part S u :=
  part_congr fun _ h => dite_eq_left h

theorem pure_empty {p q : Full D} (h : q ≤ p) (n : ℕ) : Pure (∅,n) p q :=
  ⟨h,fun _ _ e => (Finset.notMem_empty _ e).elim⟩

variable [OrderBot Λ] [WellFoundedLT Λ]

def Separate (S : Finset Λ) (R : (Λ → Word n) → Full D → Prop) : Prop :=
  ∀ u v r s, ¬ R u r → ¬ R v s → (⊥ ∈ S → u ⊥ = v ⊥) → ∀ i ∈ S, u i = v i

theorem paste_many (p : Full D) (S : Finset Λ) (R : (Λ → Word n) → Full D → Prop)
    (dep : ∀ u v, (∀ i ∈ S, u i = v i) → ∀ q, R u q → R v q)
    (down : ∀ u q r, r ≤ q → R u q → R u r)
    (each : ∀ u, ∃ r ≤ p.part S u, R u r) (sep : Separate S R) :
    ∃ q, Pure (S,n) p q ∧ ∀ u, R u (q.part S u) := by
  induction S using Finset.induction_on_min generalizing p R with
  | empty =>
    obtain ⟨r,l,h⟩ := each default
    rw [part_self] at l
    exact ⟨r,pure_empty l n,fun u => by
      rw [part_self]
      exact dep _ _ (by simp) _ h⟩
  | insert k S higher ih =>
    have hk : k ∉ S := fun h => (higher _ h).false
    have no : (⊥ : Λ) ∉ S := fun h => not_lt_bot (higher _ h)
    let P (w : Word n) := p.part {k} (fun _ => w)
    let T (w : Word n) (u : Λ → Word n) := R (Function.update u k w)
    have agree (w : Word n) (u v : Λ → Word n) (same : ∀ i ∈ S, u i = v i) :
        ∀ i ∈ insert k S, Function.update u k w i = Function.update v k w i := by
      intro i l
      rcases Finset.mem_insert.mp l with rfl|e
      · simp
      have ne := (higher _ e).ne'
      simp [ne,same i e]
    have solve (w : Word n) :
        ∃ r, Pure (S,n) (P w) r ∧ ∀ u, T w u (r.part S u) := by
      refine ih (P w) (T w) (fun u v e => dep _ _ (agree w u v e))
        (fun _ => down _) (fun u => ?_) ?_
      · unfold P T
        rw [part_split p hk]
        exact each _
      intro u v r s bad bad' _ i hi
      have e := sep _ _ _ _ bad bad' (by
        intro e
        have he := (Finset.mem_insert.mp e).resolve_right no
        rw [he]; simp) i (Finset.mem_insert_of_mem hi)
      simpa [(higher _ hi).ne'] using e
    choose r hr good using solve
    have center : ∃ b : Word n, ∀ w, k ≠ ⊥ → w ≠ b → ∀ u a, T w u a := by
      by_cases all : ∀ w u a, T w u a
      · exact ⟨default,fun w _ _ => all w⟩
      push Not at all
      obtain ⟨b,u,a,bad⟩ := all
      refine ⟨b,fun w ne diff v d => by_contra fun bad' => diff ?_⟩
      have e := sep _ _ _ _ bad' bad (fun h =>
        (ne (Finset.mem_insert.mp h |>.resolve_right no).symm).elim) k (Finset.mem_insert_self _ _)
      simpa using e
    obtain ⟨b,hb⟩ := center
    let root := (r b).cut k
    have root_le (w) : root ≤ (P w).cut k := by
      have l := cut_mono (hr b).sub k
      simpa only [root,P,part_cut] using l
    have branches (w : Word n) : ∃ z, Pure (S,n) (P w) z ∧ z.cut k = root ∧
        ∀ u, T w u (z.part S u) := by
      by_cases e : w = b
      · subst w; exact ⟨_,hr _,rfl,good _⟩
      by_cases ek : k = ⊥
      · have eq : (r w).cut k = root := by
          unfold root; rw [ek,WithTop.coe_bot]
          exact Subsingleton.elim _ _
        exact ⟨_,hr w,eq,good w⟩
      exact ⟨_,splice_pure (root_le w) (fun _ e => (higher _ e).le) n,
        cut_splice _ _,fun u => hb w ek e u _⟩
    choose a ha init valid using branches
    let B : Fork p k n := ⟨a,fun w => (ha w).sub,fun w v => (init w).trans (init v).symm⟩
    refine ⟨B.join,B.join_pure ha,fun u => down _ _ _ (B.join_part u) ?_⟩
    have ok := valid (u k) u
    unfold T at ok
    rw [Function.update_eq_self] at ok
    exact ok

theorem paste_one (p : Full D) (a : Assignment S n) (r : Full D) (le : r ≤ face S a p) :
    ∃ q, Pure (S,n) p q ∧ face S a q ≤ r := by
  let R (u : Λ → Word n) (t : Full D) := stamp S u = a → t ≤ r
  have each (u) : ∃ t ≤ p.part S u, R u t := by
    by_cases e : stamp S u = a
    · exact ⟨r,by simpa only [← e,face_stamp] using le,fun _ => le_rfl⟩
    exact ⟨_,le_rfl,fun h => (e h).elim⟩
  have sep : Separate S R := by
    intro u v t z bad fail _ i hi
    have e : stamp S u = a := by_contra fun ne => bad fun h => (ne h).elim
    have l : stamp S v = a := by_contra fun ne => fail fun h => (ne h).elim
    exact congrFun (e.trans l.symm) ⟨i,hi⟩
  obtain ⟨q,l,h⟩ := paste_many p S R
    (fun _ _ e _ u t => u ((stamp_eq e).trans t))
    (fun _ _ _ le hr e => le.trans (hr e)) each sep
  exact ⟨q,l,h (full a) (stamp_full a)⟩

theorem paste_pair (p : Full D) {a b : Assignment S n} (diff : Apart a b)
    (r s : Full D) (lr : r ≤ face S a p) (ls : s ≤ face S b p) :
    ∃ q, Pure (S,n) p q ∧ face S a q ≤ r ∧ face S b q ≤ s := by
  obtain ⟨first,e⟩ := diff
  have ne : a ≠ b := fun h => e (congrFun h _)
  let R (u : Λ → Word n) (t : Full D) :=
    (stamp S u = a → t ≤ r) ∧ (stamp S u = b → t ≤ s)
  have each (u) : ∃ t ≤ p.part S u, R u t := by
    by_cases ea : stamp S u = a
    · exact ⟨r,by simpa only [← ea,face_stamp] using lr,fun _ => le_rfl,
        fun eq => (ne (ea.symm.trans eq)).elim⟩
    by_cases eb : stamp S u = b
    · exact ⟨s,by simpa only [← eb,face_stamp] using ls,fun h => (ea h).elim,fun _ => le_rfl⟩
    exact ⟨_,le_rfl,fun h => (ea h).elim,fun h => (eb h).elim⟩
  have cases' (u t) (bad : ¬ R u t) : stamp S u = a ∨ stamp S u = b := by
    by_contra! h
    exact bad ⟨fun v => (h.1 v).elim,fun v => (h.2 v).elim⟩
  have sep : Separate S R := by
    intro u v t z bad fail agree i hi
    have e' : stamp S u ⟨⊥,first⟩ = stamp S v ⟨⊥,first⟩ := agree first
    have eq : stamp S u = stamp S v := by
      rcases cases' u t bad with h|h <;> rcases cases' v z fail with l|l
      · exact h.trans l.symm
      · rw [h,l] at e'; exact (e e').elim
      · rw [h,l] at e'; exact (e e'.symm).elim
      exact h.trans l.symm
    exact congrFun eq ⟨i,hi⟩
  obtain ⟨q,l,h⟩ := paste_many p S R
    (fun _ _ w _ u => ⟨fun h => u.1 ((stamp_eq w).trans h),fun h => u.2 ((stamp_eq w).trans h)⟩)
    (fun _ _ _ sub hr => ⟨fun w => sub.trans (hr.1 w),fun w => sub.trans (hr.2 w)⟩) each sep
  exact ⟨q,l,(h (full a)).1 (stamp_full a),(h (full b)).2 (stamp_full b)⟩

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
