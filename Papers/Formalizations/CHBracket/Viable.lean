import Formalizations.CHBracket.ContinuousDecisions

/-!
# Viable prefixes of countable witness codes

If every next digit can be avoided densely, simultaneous fusion for
countably many digits yields a condition with no witness at all.
At a viable prefix choose the least digit with a viable refinement.
This choice is irrevocable on that refinement.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Witness
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {Y : ℕ → Type}
    {R : A Λ → (∀ n, Y n) → Prop} {p q : Full D} {m n : ℕ} {u v : ∀ n, Y n}


def EqTo (m : ℕ) (u v : ∀ n, Y n) := ∀ i < m, u i = v i

theorem EqTo.trans {w : ∀ n, Y n} (a : EqTo m u v) (b : EqTo m v w) : EqTo m u w :=
  fun i hi => (a i hi).trans (b i hi)

theorem EqTo.symm (a : EqTo m u v) : EqTo m v u := fun i hi => (a i hi).symm

def Viable (R : A Λ → (∀ n, Y n) → Prop) (p : Full D) (m : ℕ) (u : ∀ n, Y n) :=
  ∀ q ≤ p, ∃ x v, R (q.f x) v ∧ EqTo m u v

theorem Viable.down (h : Viable R p m u) (l : q ≤ p) : Viable R q m u :=
  fun r k => h r (k.trans l)

theorem Viable.trim (h : Viable R p n u) (l : m ≤ n) : Viable R p m u := by
  intro r k
  obtain ⟨x,v,w,e⟩ := h _ k
  exact ⟨x,v,w,fun i hi => e i (hi.trans_le l)⟩

variable [∀ n, Countable (Y n)]

def num {T : Type} [Countable T] : T → ℕ := (Countable.exists_injective_nat T).choose

theorem num_inj {T : Type} [Countable T] : Function.Injective (num (T := T)) :=
  (Countable.exists_injective_nat T).choose_spec

def Best (R : A Λ → (∀ n, Y n) → Prop) (p : Full D) (m : ℕ) (u : ∀ n, Y n) :=
  Viable R p m u ∧ ∀ i < m, ∀ q ≤ p, ∀ v, EqTo i u v → Viable R q (i+1) v → num (u i) ≤ num (v i)

theorem Best.down (h : Best R p m u) (l : q ≤ p) : Best R q m u :=
  ⟨h.1.down l,fun _ hi _ k => h.2 _ hi _ (k.trans l)⟩

theorem Best.trim (h : Best R p n u) (l : m ≤ n) : Best R p m u :=
  ⟨h.1.trim l,fun _ hi => h.2 _ (hi.trans_le l)⟩

theorem Best.agree (a : Best R p m u) (b : Best R p m v) : EqTo m u v := by
  induction m with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    have e := ih (a.trim (Nat.le_succ _)) (b.trim (Nat.le_succ _))
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|k
    · exact num_inj (le_antisymm (a.2 _ hi p le_rfl v e b.1)
        (b.2 _ hi p le_rfl u e.symm a.1))
    exact e _ k

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem Viable.next (h : Viable R p m u) :
    ∃ q ≤ p, ∃ v, EqTo m u v ∧ Viable R q (m+1) v := by
  by_contra! fail
  let avoid (k : ℕ) (r : Full D) := ∀ x v, R (r.f x) v → EqTo m u v → num (v m) ≠ k
  have lower (k q r) (l : r ≤ q) (a : avoid k q) : avoid k r := by
    intro x v e
    exact a (Plan.pull l x) v (by rwa [Plan.apply_pull])
  have dense (k q) (l : q ≤ p) : ∃ r ≤ q, avoid k r := by
    by_cases t : avoid k q
    · exact ⟨_,le_rfl,t⟩
    unfold avoid at t
    push Not at t
    obtain ⟨x,v,_,e,rfl⟩ := t
    have f := fail _ l v e
    unfold Viable at f
    push Not at f
    obtain ⟨r,a,b⟩ := f
    refine ⟨r,a,fun y w hw ew same => b y w hw ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|k
    · exact num_inj same.symm
    exact (e _ k).symm.trans (ew _ k)
  obtain ⟨q,l,S,_,f⟩ := continuous_decisions p avoid lower dense
  obtain ⟨x,v,e,t⟩ := h q l
  let k := num (v m)
  exact f k x (untag (S k) k x) v (by rwa [cell_center]) t rfl

theorem Best.next (h : Best R p m u) :
    ∃ q ≤ p, ∃ v, Best R q (m+1) v := by
  let good (k : ℕ) := ∃ q ≤ p, ∃ v, EqTo m u v ∧ Viable R q (m+1) v ∧ num (v m) = k
  have ok : ∃ k, good k := by
    obtain ⟨q,l,v,e,a⟩ := h.1.next
    exact ⟨_,q,l,v,e,a,rfl⟩
  obtain ⟨q,l,v,e,a,number⟩ := Nat.find_spec ok
  refine ⟨q,l,v,a,fun i hi r le w ew b => ?_⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|k
  · rw [number]
    exact Nat.find_min' ok ⟨r,le.trans l,w,e.trans ew,b,rfl⟩
  rw [← e _ k]
  exact h.2 i k r (le.trans l) w (fun j hj => (e _ (hj.trans k)).trans (ew _ hj)) b

theorem best_dense (total : ∀ x, ∃ v, R x v) (m : ℕ) (p : Full D) :
    ∃ q ≤ p, ∃ v, Best R q m v := by
  induction m with
  | zero =>
    obtain ⟨u,_⟩ := total default
    refine ⟨p,le_rfl,u,fun r _ => ?_,by simp⟩
    obtain ⟨v,e⟩ := total (r.f default)
    exact ⟨default,v,e,by simp [EqTo]⟩
  | succ m ih =>
    obtain ⟨q,l,_,a⟩ := ih
    obtain ⟨r,u,h⟩ := a.next
    exact ⟨r,u.trans l,h⟩

end Witness

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
