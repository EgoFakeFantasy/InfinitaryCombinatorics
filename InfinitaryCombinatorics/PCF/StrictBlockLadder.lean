import InfinitaryCombinatorics.PCF.CountableFullRows

/-!
# One ordinary-width ladder for the terminal and the entire late tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Slot zero is terminal, slot n+1 is the positive row of
successor height a+n+1. Every slot uses the same Fréchet law. -/
structure StrictBlockLadder (k : Point δ → Cardinal.{u}) (T : Set (Point δ))
    (i : Point δ) (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop extends
    StationRowLadder k T i (fun _ _ => True) (aboveSlot a) e c where
  higher : omegaStep (omegaStep (k i)) < c 0
  late : ∀ n, finStep (omegaStep (k i)) (a+n+1) ≤ c (n+1) ∧ c (n+1) ≤ c 0
  width : ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i)

theorem StrictBlockLadder.monotone (p : StrictBlockLadder k T i a e c) (h : T ⊆ S) :
    StrictBlockLadder k S i a e c :=
  ⟨⟨p.increasing,fun n => ⟨h (p.sites n).1,(p.sites n).2⟩,p.finalSeg,p.tests,
    p.actual,p.stable⟩,p.higher,p.late,p.width⟩

theorem StrictBlockLadder.strict_pp (p : StrictBlockLadder k T i a e c) :
    omegaStep (omegaStep (k i)) < pseudopower (k i) :=
  p.higher.trans_le (p.width 0).2

theorem StrictBlockLadder.full (p : StrictBlockLadder k T i a e c) :
    FullRowsOn k ((Ideal.finiteSet ℕ).pushforward e) i a (c 0) := by
  refine ⟨p.actual 0,p.higher,fun m hm => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨c (n+1),(p.late n).2,p.actual (n+1),(p.late n).1⟩

end InfinitaryCombinatorics.PCF
