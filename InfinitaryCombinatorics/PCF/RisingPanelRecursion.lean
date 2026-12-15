import InfinitaryCombinatorics.PCF.OrderedLowLaw

/-!
# Simultaneously increasing original anchors and lower cofinalities
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
def MarkedGrowth (k : Point δ → Cardinal.{u}) (T : Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (P : ℕ → Set (Point δ)) (x : ℕ → Point δ)
    (q : ℕ → Cardinal.{u}) : Prop :=
  StrictMono x ∧ StrictMono q ∧
  ∀ n, x n ∈ P n ∧ x n ∈ T ∩ Iio i ∧ omegaStep^[n] (k i) < q n ∧ q n < τ

theorem ExactPanel.rising_sequence (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (P n))
    (hy : Y ⊆ Z) (hc : IsCofinal Y) :
    ∃ x q, ∃ z : ℕ → Set ℕ, MarkedGrowth k T i τ P x q ∧ Antitone z ∧
      ∀ n, z n ⊆ Y ∧ IsCofinal (z n) ∧ SpectralTrace (s (x n)) (heightFr (z n)) (q n) (q n) := by
  classical
  choose step p v hwit using h.rising_step hs hk hp hw hB hU ht hl hP
  let D : ℕ → HeightRectangle U Z := Nat.rec ⟨univ,U.eventually_of_forall (fun _ => trivial),Y,hy,hc⟩ step
  let x : ℕ → Point δ := fun n => p n (D n)
  let q : ℕ → Cardinal.{u} := fun n => v n (D n)
  have he (n) : RisingStep k s T i τ P n (D n) (D (n+1)) (x n) (q n) := hwit n (D n)
  have ha : Antitone fun n => (D n).heights := antitone_nat_of_succ_le (fun n => (he n).sub)
  have hx : StrictMono x := strictMono_nat_of_lt_succ
    (fun n => (he n).beyond _ (he (n+1)).mem)
  have hq : StrictMono q := strictMono_nat_of_lt_succ
    (fun n => (he n).jump _ ⟨_,(he (n+1)).mem,(he (n+1)).occurs⟩)
  exact ⟨x,q,fun n => (D (n+1)).heights,⟨hx,hq,
    fun n => ⟨(he n).mark,(he n).site,(he n).lower,(he n).upper⟩⟩,
    fun _ _ h' => ha (Nat.succ_le_succ h'),fun n =>
      ⟨ha (Nat.zero_le (n+1)),(D (n+1)).cofinal,(he n).actual⟩⟩

end InfinitaryCombinatorics.PCF
