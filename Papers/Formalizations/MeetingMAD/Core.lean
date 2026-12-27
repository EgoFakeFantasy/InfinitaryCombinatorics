import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic

/-!
# Finite derivative calculus

The basic local operator and its consequences for block arrays.
All mathematical hypotheses on a block rank are explicit.
-/

namespace Formalizations.MeetingMAD

open Set

universe u

variable {α : Type u}

/-- A block derivative: add one candidate and test the preceding derivative. -/
def derivative (D : Set α) (rank : Set α → ℕ) (cap : ℕ → ℕ) :
    ℕ → Set α → Set α
  | 0, W => W
  | j + 1, W => {x ∈ D | cap j < rank (derivative D rank cap j (insert x W))}

theorem derivative_mono {D : Set α} {rank : Set α → ℕ}
    (hr : Monotone rank) {cap : ℕ → ℕ} (j : ℕ) :
    Monotone (derivative D rank cap j) := by
  induction j with
  | zero => exact monotone_id
  | succ j ih =>
    intro A B h x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (hr (ih (insert_subset_insert h)))⟩

theorem derivative_domain_mono {D E : Set α} (hDE : D ⊆ E)
    {rank s : Set α → ℕ} (hrs : ∀ A B, A ⊆ B → rank A ≤ s B)
    {cap : ℕ → ℕ} (j : ℕ) {A B : Set α} (hAB : A ⊆ B) :
    derivative D rank cap j A ⊆ derivative E s cap j B := by
  induction j generalizing A B with
  | zero => exact hAB
  | succ j ih =>
    intro x hx
    exact ⟨hDE hx.1, lt_of_lt_of_le hx.2 (hrs _ _ (ih (insert_subset_insert hAB)))⟩

/-- If the next derivative does not contain an admissible candidate, adding it
preserves the current cap. -/
theorem derivative_add_preserves {D : Set α} {rank : Set α → ℕ}
    {cap : ℕ → ℕ} {j : ℕ} {A : Set α} {x : α}
    (hx : x ∈ D) (hn : x ∉ derivative D rank cap (j+1) A) :
    rank (derivative D rank cap j (insert x A)) ≤ cap j := by
  by_contra! h
  exact hn ⟨hx,h⟩

abbrev Bank (α : Type u) := ℕ → Set α

def TailSubset (A B : Bank α) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, A n ⊆ B n

theorem TailSubset.refl (A : Bank α) : TailSubset A A :=
  ⟨0, fun _ _ => Subset.rfl⟩

theorem TailSubset.trans {A B C : Bank α}
    (hAB : TailSubset A B) (hBC : TailSubset B C) : TailSubset A C := by
  obtain ⟨a,ha⟩ := hAB
  obtain ⟨b,hb⟩ := hBC
  exact ⟨max a b, fun n hn => (ha n (le_trans (le_max_left _ _) hn)).trans
    (hb n (le_trans (le_max_right _ _) hn))⟩

def TailBound (r : ℕ → Set α → ℕ) (A : Bank α) (K : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, r n (A n) ≤ K

def Small (r : ℕ → Set α → ℕ) (A : Bank α) : Prop :=
  ∃ K, TailBound r A K

def Positive (r : ℕ → Set α → ℕ) (A : Bank α) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, K < r n (A n)

theorem positive_iff_not_small (r : ℕ → Set α → ℕ) (A : Bank α) :
    Positive r A ↔ ¬Small r A := by
  simp only [Positive, Small, TailBound]
  push Not
  rfl

def TailDisjoint (A B : Bank α) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Disjoint (A n) (B n)

def bankDeriv (D : Bank α) (r : ℕ → Set α → ℕ) (cap : ℕ → ℕ)
    (j : ℕ) (A : Bank α) : Bank α :=
  fun n => derivative (D n) (r n) cap j (A n)

theorem bankDeriv_mono {D : Bank α} {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) {cap j} {A B : Bank α}
    (h : TailSubset A B) : TailSubset (bankDeriv D r cap j A) (bankDeriv D r cap j B) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N, fun n hn => derivative_mono (hr n) j (hN n hn)⟩

def EmptySurvives (D : Bank α) (r : ℕ → Set α → ℕ) (cap : ℕ → ℕ) : Prop :=
  ∀ j, TailBound r (bankDeriv D r cap j (fun _ => ∅)) (cap j)

/-- Schedules are actual countable upper bounds, not merely a bound in an
ambient enlargement. -/
def CountablyDirected (F : Set (Bank α)) : Prop :=
  ∀ f : ℕ → Bank α, (∀ i, f i ∈ F) →
    ∃ U ∈ F, ∀ i, TailSubset (f i) U

theorem CountablyDirected.pair {F : Set (Bank α)} (hF : CountablyDirected F)
    {A B : Bank α} (hA : A ∈ F) (hB : B ∈ F) :
    ∃ U ∈ F, TailSubset A U ∧ TailSubset B U := by
  classical
  obtain ⟨U,hU,h⟩ := hF (fun i => if i = 0 then A else B) (by intro i; split <;> assumption)
  exact ⟨U,hU, by simpa using h 0, by simpa using h 1⟩

/-- An internally countably directed family of small monotone ranks has
a single eventual numerical bound. -/
theorem uniform_bound {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) {F : Set (Bank α)}
    (hF : CountablyDirected F) (hs : ∀ A ∈ F, Small r A) :
    ∃ K, ∀ A ∈ F, TailBound r A K := by
  classical
  by_contra! h
  choose A hA hbad using h
  obtain ⟨U,hU,hup⟩ := hF A hA
  obtain ⟨K,N,hN⟩ := hs U hU
  obtain ⟨M,hM⟩ := hup K
  apply hbad K
  exact ⟨max N M, fun n hn => le_trans (hr n (hM n (le_trans (le_max_right _ _) hn)))
    (hN n (le_trans (le_max_left _ _) hn))⟩

/-- The image of an actual directed family under an eventually monotone map
is again directed. -/
theorem CountablyDirected.image {F : Set (Bank α)} (hF : CountablyDirected F)
    (φ : Bank α → Bank α)
    (hm : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B)) :
    CountablyDirected (φ '' F) := by
  classical
  intro f hf
  choose g hg hgf using hf
  obtain ⟨U,hU,hup⟩ := hF g hg
  refine ⟨φ U, ⟨U,hU,rfl⟩, ?_⟩
  intro i
  rw [← hgf i]
  exact hm _ _ (hup i)

def Admissible (D A : Bank α) : Prop := ∀ n, A n ⊆ D n

/-- A directed escape is positive in the given bank and eventually
disjoint from each of the actual old arrays. -/
def DirectedEscape (D : Bank α) (r : ℕ → Set α → ℕ) : Prop :=
  ∀ F : Set (Bank α), CountablyDirected F →
    (∀ A ∈ F, Admissible D A) →
    (∀ A ∈ F, Small r A) →
    ∃ R, Admissible D R ∧ Positive r R ∧ ∀ A ∈ F, TailDisjoint R A

/-- Stage of the derivative construction. The transformation is blockwise,
monotone, always supported in the held domain on admissible input, and small
on every actual old array. -/
structure DerivativeStage (D : Bank α) (r : ℕ → Set α → ℕ)
    (F : Set (Bank α)) where
  op : ℕ → Set α → Set α
  mono : ∀ n, Monotone (op n)
  admissible : ∀ A, Admissible D A → Admissible D (fun n => op n (A n))
  small : ∀ A ∈ F, Small r (fun n => op n (A n))

namespace DerivativeStage

variable {D : Bank α} {r : ℕ → Set α → ℕ} {F : Set (Bank α)}

theorem hasCap (h : DerivativeStage D r F)
    (hr : ∀ n, Monotone (r n)) (hF : CountablyDirected F) :
    ∃ K, ∀ A ∈ F, TailBound r (fun n => h.op n (A n)) K := by
  let φ : Bank α → Bank α := fun A n => h.op n (A n)
  have hm : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B) := by
    intro A B hab
    obtain ⟨N,hN⟩ := hab
    exact ⟨N, fun n hn => h.mono n (hN n hn)⟩
  have hs : ∀ A ∈ φ '' F, Small r A := by
    rintro _ ⟨A,hA,rfl⟩
    exact h.small A hA
  obtain ⟨K,hK⟩ := uniform_bound hr (hF.image φ hm) hs
  exact ⟨K, fun A hA => hK (φ A) ⟨A,hA,rfl⟩⟩

noncomputable def cap (h : DerivativeStage D r F)
    (hr : ∀ n, Monotone (r n)) (hF : CountablyDirected F) : ℕ :=
  Classical.choose (h.hasCap hr hF)

theorem cap_spec (h : DerivativeStage D r F)
    (hr : ∀ n, Monotone (r n)) (hF : CountablyDirected F) :
    ∀ A ∈ F, TailBound r (fun n => h.op n (A n)) (h.cap hr hF) :=
  Classical.choose_spec (h.hasCap hr hF)

/-- Failure of escape implies that the next derivative is small:
a positive derivative itself would be a simultaneous escape. -/
noncomputable def next (h : DerivativeStage D r F)
    (hr : ∀ n, Monotone (r n)) (hF : CountablyDirected F)
    (hD : ∀ A ∈ F, Admissible D A)
    (hfail : ∀ R, Admissible D R → Positive r R →
      ∃ A ∈ F, ¬ TailDisjoint R A) : DerivativeStage D r F where
  op n A := {x ∈ D n | h.cap hr hF < r n (h.op n (insert x A))}
  mono n A B hab x hx :=
    ⟨hx.1, lt_of_lt_of_le hx.2 (hr n (h.mono n (insert_subset_insert hab)))⟩
  admissible A hA n x hx := hx.1
  small A hA := by
    let R : Bank α := fun n => {x ∈ D n | h.cap hr hF < r n (h.op n (insert x (A n)))}
    change Small r R
    by_contra hnot
    have hpos : Positive r R := (positive_iff_not_small _ _).2 hnot
    obtain ⟨B,hB,hRB⟩ := hfail R (fun n x hx => hx.1) hpos
    obtain ⟨U,hU,hAU,hBU⟩ := hF.pair hA hB
    obtain ⟨N,hN⟩ := hAU
    obtain ⟨M,hM⟩ := hBU
    obtain ⟨L,hL⟩ := h.cap_spec hr hF U hU
    apply hRB
    refine ⟨max N (max M L), fun n hn => Set.disjoint_left.mpr ?_⟩
    intro x hx hxb
    have hax : insert x (A n) ⊆ U n :=
      insert_subset (hM n (by omega) hxb) (hN n (by omega))
    exact (not_lt_of_ge (le_trans (hr n (h.mono n hax)) (hL n (by omega)))) hx.2

end DerivativeStage

/-- Non-survival is a sufficient criterion for directed escape. The proof
constructs the sequence of caps from actual directed upper bounds. -/
theorem directedEscape_of_no_survival {D : Bank α} {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) (hpos : Positive r D)
    (hcollapse : ∀ c, ¬ EmptySurvives D r c) :
    DirectedEscape D r := by
  classical
  intro F hF hD hs
  by_contra h
  have hfail : ∀ R, Admissible D R → Positive r R →
      ∃ A ∈ F, ¬ TailDisjoint R A := by
    intro R hRD hR
    by_contra hn
    apply h
    exact ⟨R,hRD,hR,fun A hA => by by_contra hRA; exact hn ⟨A,hA,hRA⟩⟩
  obtain ⟨W,hW,_⟩ := hfail D (fun _ => Subset.rfl) hpos
  let init : DerivativeStage D r F := ⟨fun _ A => A, fun _ => monotone_id,
    fun _ hA => hA, hs⟩
  let stages : ℕ → DerivativeStage D r F :=
    Nat.rec init (fun _ h => h.next hr hF hD hfail)
  let c : ℕ → ℕ := fun j => (stages j).cap hr hF
  have heq : ∀ j n A, (stages j).op n A = derivative (D n) (r n) c j A := by
    intro j
    induction j with
    | zero => intro n A; rfl
    | succ j ih =>
      intro n A
      change {x ∈ D n | c j < r n ((stages j).op n (insert x A))} = _
      rw [derivative]
      simp only [ih]
  apply hcollapse c
  intro j
  obtain ⟨N,hN⟩ := (stages j).cap_spec hr hF W hW
  refine ⟨N,fun n hn => ?_⟩
  change r n (derivative (D n) (r n) c j ∅) ≤ c j
  rw [← heq]
  exact le_trans (hr n ((stages j).mono n (empty_subset _))) (hN n hn)

end Formalizations.MeetingMAD