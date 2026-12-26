import Formalizations.CHBracket.FiniteConfig

/-!
# Splitting one history bit while preserving earlier coordinates

To duplicate all the groups without choosing a representative for
each quotient, paste a mask into every word. Repetitions are harmless
because the finite-configuration lemma preserves all common prefixes.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.History
open Set
variable {I : Type} [LinearOrder I] {π : ℕ → I} {n : ℕ}

def Same (π : ℕ → I) (i : I) (a b : Word n) : Prop :=
  ∀ k : Fin n, π k.val ≤ i → a k = b k

def Respects (π : ℕ → I) (v : Word n → X) : Prop :=
  ∀ a b i, Same π i a b → Through π i (v a) (v b)

def mask (π : ℕ → I) (i : I) (a : Word n) : Word n :=
  fun k => if π k.val ≤ i then a k else false

def paste (π : ℕ → I) (i : I) (z a : Word n) : Word n :=
  fun k => if π k.val ≤ i then z k else a k

theorem mask_eq {a b : Word n} {i : I} (h : Same π i a b) :
    mask π i a = mask π i b := by
  funext k
  by_cases hk : π k.val ≤ i
  · simp [mask,hk,h k hk]
  simp [mask,hk]

theorem pasted (π : ℕ → I) (i : I) (z a b : Word n) :
    Same π i (paste π i z a) (paste π i z b) :=
  fun k hk => by simp [paste,hk]

@[simp] theorem paste_mask (π : ℕ → I) (i : I) (a : Word n) :
    paste π i (mask π i a) a = a := by
  funext k
  by_cases hk : π k.val ≤ i <;> simp [paste,mask,hk]

/-- A duplicate of the entire array. At cuts below i its values agree
coordinatewise with the old array. At and beyond i the two compared
entries use the same mask. -/
theorem copy {H : Set X} (hs : CanSplit π H) (v : Word n → X)
    (hv : ∀ a, v a ∈ H) (respect : Respects π v) (i : I) (r : ℕ) :
    ∃ b : Word n → X, Respects π b ∧ ∀ a, b a ∈ H ∧ Agree r (v a) (b a) ∧
      Before π i (v a) (b a) ∧ digit π i (v a) ≠ digit π i (b a) := by
  choose w hw hk using fun z : Word n => hs (Word n) (fun a => v (paste π i z a)) i r
    (fun _ => hv _) (fun _ _ => respect _ _ _ (pasted _ _ _ _ _))
  let b := fun a => w (mask π i a) a
  have good (a) : b a ∈ H ∧ Agree r (v a) (b a) ∧
      Before π i (v a) (b a) ∧ digit π i (v a) ≠ digit π i (b a) := by
    simpa only [b,paste_mask] using hw (mask π i a) a
  refine ⟨b,?_,good⟩
  intro a c j e
  rcases lt_or_ge j i with lt|le
  · intro k l
    have lk := l.trans_lt lt
    exact ((good a).2.2.1 k lk).symm.trans
      ((respect a c j e k l).trans ((good c).2.2.1 k lk))
  have m : mask π i a = mask π i c := mask_eq (fun k l => e k (l.trans le))
  unfold b
  rw [m]
  apply hk
  rw [← m,paste_mask,m,paste_mask]
  exact respect a c j e

def prev (a : Word (n+1)) : Word n := fun j => a j.castSucc
def bit (a : Word (n+1)) : Bool := a (Fin.last n)

@[simp] theorem prev_clip (n : ℕ) (x : X) : prev (clip (n+1) x) = clip n x := rfl
@[simp] theorem bit_clip (n : ℕ) (x : X) : bit (clip (n+1) x) = x n := rfl

def grow (v b : Word n → X) (a : Word (n+1)) : X :=
  if bit a then b (prev a) else v (prev a)

theorem grow_respects {v b : Word n → X} (hv : Respects π v) (hb : Respects π b)
    (early : ∀ a, Before π (π n) (v a) (b a)) : Respects π (grow v b) := by
  intro a c i e
  have same : Same π i (prev a) (prev c) := fun j h => e j.castSucc h
  by_cases l : π n ≤ i
  · have bits : bit a = bit c := e (Fin.last n) l
    unfold grow
    rw [bits]
    split
    · exact hb _ _ i same
    · exact hv _ _ i same
  intro k hk
  have lt : π k < π n := hk.trans_lt (lt_of_not_ge l)
  have pre (t : Word (n+1)) : grow v b t k = v (prev t) k := by
    unfold grow
    split
    · exact (early _ _ lt).symm
    · rfl
  rw [pre,pre]
  exact hv _ _ i same k hk

/-- One common finite bound separates all old/new pairs of the same
group. The separation is witnessed on the coordinate actually split. -/
theorem separated {v b : Word n → X} (i : I)
    (diff : ∀ a, digit π i (v a) ≠ digit π i (b a)) (hv : Respects π v) :
    ∃ r, ∀ a c : Word (n+1), Same π i (prev a) (prev c) → bit a ≠ bit c →
      ∃ k < r, π k = i ∧ grow v b a k ≠ grow v b c k := by
  have ex (a : Word n) : ∃ k, π k = i ∧ v a k ≠ b a k := by
    by_contra! he
    exact diff a (digit_eq.mpr he)
  choose k hk ne using ex
  obtain ⟨r,hr⟩ := Finite.exists_le k
  refine ⟨r+1,fun a c same e => ?_⟩
  have eq : Through π i (v (prev a)) (v (prev c)) := hv _ _ i same
  cases ha : bit a <;> cases hc : bit c
  · exact (e (ha.trans hc.symm)).elim
  · refine ⟨_,Nat.lt_succ_of_le (hr (prev c)),hk _,?_⟩
    simp only [grow,ha,hc,Bool.false_eq_true,↓reduceIte]
    exact fun h => ne _ ((eq _ (hk _).le).symm.trans h)
  · refine ⟨_,Nat.lt_succ_of_le (hr (prev a)),hk _,?_⟩
    simp only [grow,ha,hc,Bool.false_eq_true,↓reduceIte]
    exact fun h => ne _ ((eq _ (hk _).le).trans h.symm)
  · exact (e (ha.trans hc.symm)).elim

end InfinitaryCombinatorics.Formalizations.CHBracket.History
