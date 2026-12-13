import InfinitaryCombinatorics.MAD.SplitCofinality

/-! Binary positive refinements as in Mildenberger–Raghavan–Steprāns.
A member following two different branches would split at the first fork. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

variable {X : SIndex → Set ℕ}

def side (s : Set ℕ) (v : Bool) := if v then s else sᶜ

theorem side_flip (t : Set ℕ) (v : Bool) : side t (!v) = (side t v)ᶜ := by
  cases v <;> simp [side]

theorem split_sides (t s : Set ℕ) :
    R0.Splits t s ↔ ∀ v, (s ∩ side t v).Infinite := by
  constructor
  · rintro ⟨h,k⟩ (_|_)
    · exact k
    · exact h
  · exact fun h => ⟨h true,h false⟩

def Follow (X : SIndex → Set ℕ) (f : ℕ → Bool) (d : ℕ → SIndex) (a : Set ℕ) :=
  ∀ n, (a ∩ side (X (d n)) (f n)).Infinite ∧ ¬ R0.Splits (X (d n)) a

theorem fresh_branch (hx : PositiveSplitters (range X))
    (ha : ADFamily A) (hc : #A < 𝔠) (hs : ¬ InIdeal A s) :
    ∃ (Q : ℕ → Set ℕ) (d : ℕ → SIndex) (f : ℕ → Bool),
      Q 0 = s ∧ Antitone Q ∧ (∀ n, ¬ InIdeal A (Q n)) ∧
      (∀ n, Q (n+1) = Q n ∩ side (X (d n)) (f n)) ∧
      (∀ n i, i < d n → ¬ PosSplit A (Q n) (X i)) ∧
      ∀ a ∈ A, ¬ Follow X f d a := by
  classical
  let Y := {u : Set ℕ // ¬ InIdeal A u}
  have ex (u : Y) : ∃ i, PosSplit A u.val (X i) ∧ ∀ j, j < i → ¬ PosSplit A u.val (X j) := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hx A ha _ u.property
    obtain ⟨j,hj,hm⟩ := wellFounded_lt.has_min {j | PosSplit A u.val (X j)} ⟨i,hi⟩
    exact ⟨j,hj,fun k hk he => hm k he hk⟩
  choose cut hcut hmin using ex
  let next (u : Y) (v : Bool) : Y := ⟨u.val ∩ side (X (cut u)) v,by
    cases v
    · exact (hcut u).2
    · exact (hcut u).1⟩
  let q (f : ℕ → Bool) : ℕ → Y := Nat.rec ⟨s,hs⟩ (fun n u => next u (f n))
  let Q (f n) := (q f n).val
  let d (f n) := cut (q f n)
  have eq (f n) : Q f (n+1) = Q f n ∩ side (X (d f n)) (f n) := rfl
  have unique (a f g) (h : Follow X f (d f) a) (k : Follow X g (d g) a) :
      f = g := by
    have step (n) (he : q f n = q g n) : f n = g n := by
      by_contra hn
      apply (h n).2
      apply (split_sides _ _).mpr
      intro v
      by_cases hv : v = f n
      · rw [hv]
        exact (h n).1
      have hv' : v = g n := by
        revert hn hv
        cases f n <;> cases g n <;> cases v <;> simp
      rw [hv',show d f n = d g n from congrArg cut he]
      exact (k n).1
    funext n
    apply step
    induction n with
    | zero => rfl
    | succ n ih =>
      change next (q f n) (f n) = next (q g n) (g n)
      rw [step n ih,ih]
  have free : ∃ f, ∀ a ∈ A, ¬ Follow X f (d f) a := by
    by_contra! hn
    choose a ham h using hn
    have inj : Function.Injective (fun f => (⟨a f,ham f⟩ : A)) := by
      intro f g e
      have he : a f = a g := congrArg Subtype.val e
      exact unique _ f g (h f) (he.symm ▸ h g)
    apply hc.not_ge
    simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective inj
  obtain ⟨f,hf⟩ := free
  exact ⟨Q f,d f,f,rfl,antitone_nat_of_succ_le (fun n => inter_subset_left),
    fun n => (q f n).property,eq f,fun n => hmin (q f n),hf⟩

end InfinitaryCombinatorics.MADTheory
