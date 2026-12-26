import Formalizations.CHBracket.TestStep
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-!
# A reservoir of tests for all perfect trees

There are two localizations. The first bounds the lengths needed to
display many extensions. The second gives a short list of actual
levels at those lengths. The construction of the tests depends only
on the two slaloms and fixed finite choices, never on the tree.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.TestPool
open Set Forcing TestStep Invariants.Localization
open scoped Classical
noncomputable section

abbrev Net := Slalom (fun _ => ℕ) Nat.succ
def Captures (s : Net) (g : ℕ → ℕ) : Prop := ∀ n, g n ∈ s.val n

def L (s : Net) (n : ℕ) : ℕ := (s.val n).sup id

/-- The finite alphabet of tree levels has an injective natural code.
Every list on the right decodes without increasing its size. -/
def enc (m : ℕ) : Finset (Word m) → ℕ :=
  (Countable.exists_injective_nat (Finset (Word m))).choose

theorem enc_inj (m : ℕ) : Function.Injective (enc m) :=
  (Countable.exists_injective_nat (Finset (Word m))).choose_spec

def blocks (s t : Net) (n : ℕ) : Finset (Finset (Word (L s n))) :=
  (t.val n).image (Function.invFun (enc (L s n)))

theorem blocks_card (s t : Net) (n : ℕ) : (blocks s t n).card ≤ n+1 :=
  Finset.card_image_le.trans (t.property n)

def Good (s t : Net) (T : Sacks.Poset) : Prop :=
  ∀ n, Ample T n (L s n) ∧ level T (L s n) ∈ blocks s t n

theorem good_pair {A : Type} (pool : A → Net) (covers : ∀ g, ∃ a, Captures (pool a) g)
    (T : Sacks.Poset) : ∃ a b, Good (pool a) (pool b) T := by
  choose m hm using ample_length T
  obtain ⟨a,ha⟩ := covers m
  obtain ⟨b,hb⟩ := covers fun n => enc _ (level T (L (pool a) n))
  refine ⟨a,b,fun n => ⟨hm n _ (Finset.le_sup (f := id) (ha n)),?_⟩⟩
  exact Finset.mem_image.mpr ⟨_,hb n,Function.leftInverse_invFun (enc_inj _) _⟩

def test (s t : Net) (n : ℕ) : Test :=
  (simultaneous n (L s n) (blocks s t n) (blocks_card s t n)).choose

def length (s : Net) : ℕ → ℕ
  | 0 => 0
  | k+1 => L s (length s k)

def sequence (s t : Net) : Tests := fun k => test s t (length s k)

theorem mod_test (s t : Net) (n : ℕ) {x y : X} (h : Agree (length s (n+1)) x y) :
    sequence s t n x = sequence s t n y :=
  (simultaneous _ _ _ (blocks_card s t (length s n))).choose_spec.1 x y h

variable {s t : Net} {T : Sacks.Poset}

theorem Good.grows (good : Good s t T) : StrictMono (length s) :=
  strictMono_nat_of_lt_succ fun n => (good (length s n)).1.1

theorem Good.finite_answers (good : Good s t T) (a : X) (n : ℕ) :
    ∃ z ∈ T.val, ∀ k < n, sequence s t k z = a k := by
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := T.property.2
    exact ⟨z,hz,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨am,mem⟩ := good (length s n)
    obtain ⟨z,hz,ag,hz'⟩ :=
      (simultaneous _ _ _ (blocks_card s t (length s n))).choose_spec.2 T mem am x hx (a n)
    refine ⟨z,hz,fun k hk => ?_⟩
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|lt
    · exact hz'
    exact (mod_test s t k (ag.shorten (good.grows.monotone lt))).symm.trans (h k lt)

theorem Good.onto (good : Good s t T) (a : X) :
    ∃ z ∈ T.val, answers (sequence s t) z = a := by
  let C (n : ℕ) := T.val ∩ {z | ∀ k < n, sequence s t k z = a k}
  have step (n) : C (n+1) ⊆ C n :=
    fun _ h => ⟨h.1,fun _ l => h.2 _ (l.trans (Nat.lt_succ_self n))⟩
  have ne (n) : (C n).Nonempty := by
    obtain ⟨z,hz,h⟩ := good.finite_answers a n
    exact ⟨z,hz,h⟩
  have closed (n) : IsClosed (C n) := by
    apply T.property.1.isClosed.inter
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (sequence s t k).continuous continuous_const
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C step ne
    (closed 0).isCompact closed
  exact ⟨z,(mem_iInter.mp hz 0).1,funext fun k =>
    (mem_iInter.mp hz (k+1)).2 k (Nat.lt_succ_self k)⟩

def even (W : Tests) : Tests := fun n => W (2*n)

theorem perfect_even {W : Tests} (sur : ∀ u, ∃ z ∈ T.val, answers W z = u) :
    PerfectFibers (even W) T := by
  intro a
  let join (b : X) : X := fun k => if k % 2 = 0 then a (k/2) else b (k/2)
  choose z hz eq using fun b => sur (join b)
  have odds (b : X) (k : ℕ) : W (2*k+1) (z b) = b k := by
    have h := congrFun (eq b) (2*k+1)
    simpa only [answers,join,show (2*k+1)%2 ≠ 0 by omega,
      show (2*k+1)/2 = k by omega,↓reduceIte] using h
  have inj : Function.Injective z := by
    intro b c h
    funext k
    rw [← odds b k,← odds c k,h]
  let D := T.val ∩ {x | answers (even W) x = a}
  have sub : range z ⊆ D := by
    rintro _ ⟨b,rfl⟩
    refine ⟨hz b,funext fun k => ?_⟩
    have h := congrFun (eq b) (2*k)
    simpa only [answers,even,join,show (2*k)%2 = 0 by omega,
      show (2*k)/2 = k by omega,↓reduceIte] using h
  have cl : IsClosed D :=
    T.property.1.isClosed.inter (isClosed_eq (answers_continuous _) continuous_const)
  obtain ⟨F,pf,ne,inc⟩ :=
    exists_perfect_nonempty_of_isClosed_of_not_countable cl (Sacks.large sub inj)
  exact ⟨⟨F,pf,ne⟩,fun _ h => (inc h).1,fun _ h => (inc h).2⟩

/-- Fixed translation from two old slaloms to a test sequence. -/
def compile (s t : Net) : Tests := even (sequence s t)

theorem Good.fibers (good : Good s t T) : PerfectFibers (compile s t) T :=
  perfect_even good.onto

theorem reservoir {A : Type} (pool : A → Net) (covers : ∀ g, ∃ a, Captures (pool a) g)
    (T : Sacks.Poset) : ∃ a b, PerfectFibers (compile (pool a) (pool b)) T := by
  obtain ⟨a,b,good⟩ := good_pair pool covers T
  exact ⟨a,b,good.fibers⟩

/-- In a single universe this already gives tests on any perfect tree.
The preceding uniform statements keep track of which data must be old. -/
theorem perfect_fibers (T : Sacks.Poset) : ∃ V, PerfectFibers V T := by
  let pool (g : ℕ → ℕ) : Net :=
    ⟨fun n => {g n},fun n => by simp⟩
  obtain ⟨a,b,h⟩ := reservoir pool (fun g => ⟨g,fun _ => Finset.mem_singleton_self _⟩) T
  exact ⟨_,h⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.TestPool
