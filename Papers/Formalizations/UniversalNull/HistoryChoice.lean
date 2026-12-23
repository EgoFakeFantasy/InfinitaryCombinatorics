import Formalizations.UniversalNull.HistoryCone

/-! Meet one requirement at each successor stage. At a genuine
limit take a continuous cone, with no demand that a chosen dense
extension there itself be continuous. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {κ : Type u} [LinearOrder κ] {P : κ → Prep s Ω}

variable {W : κ → Prep s Ω → Prep s Ω → Prop}

def HistoryStage.Ready (W : κ → Prep s Ω → Prep s Ω → Prop) {t : κ} (x : HistoryStage s Ω t) :=
  x.Smooth ∧ ∀ j (e : j < t), (∀ k, k < t → k ≤ j) → W j (x.prev ⟨j,e⟩).src x.now

theorem History.extend [WellFoundedLT κ] (n : #κ ≤ 𝔠) (room : Room Ω)
    (enough : ∀ j p, ∃ q ≤ p, W j p q) {t : κ} (before : ∃ r, r < t)
    {Y : ∀ r : Set.Iio t, HistoryStage s Ω r.val} (B : History Y) :
    ∃ z : HistoryStage s Ω t, z.Ready W ∧ ∀ i : Set.Iio t, (Y i).Link z i.property := by
  by_cases l : Middle t
  · obtain ⟨z,h,k⟩ := B.extend_limit n room l
    refine ⟨z,⟨h,?_⟩,k⟩
    intro j a b
    obtain ⟨v,x,y⟩ := l.2 j a
    exact False.elim (x.not_ge (b v y))
  have d : ¬ ∀ j, j < t → ∃ k, j < k ∧ k < t := fun h => l ⟨before,h⟩
  push Not at d
  obtain ⟨j,a,b⟩ := d
  have last (k) (e : k < t) : k ≤ j := le_of_not_gt fun h => (b k h).not_gt e
  let r : Set.Iio t := ⟨j,a⟩
  obtain ⟨q,h,k⟩ := enough j (Y r).now
  let m := Prep.arrow h
  refine ⟨(Y r).next a m,⟨fun u => (l u).elim,?_⟩,?_⟩
  · intro i e g
    have ij := le_antisymm (last i e) (g j a)
    subst i
    have eq := ((Y r).next_link a m).choose_spec.1
    rw [eq]
    exact k
  intro i
  rcases (show i ≤ r from last i.val i.property).eq_or_lt with e|e
  · subst i; exact (Y r).next_link a m
  exact HistoryStage.push_next (B.link e) a m

theorem History.thread [WellFoundedLT κ] (n : #κ ≤ 𝔠) (room : Room Ω)
    (enough : ∀ j p, ∃ q ≤ p, W j p q) (o : κ) (min : ∀ j, o ≤ j) (p : Prep s Ω) :
    ∃ X : ∀ j, HistoryStage s Ω j, (X o).now = p ∧
      (∀ j, (X j).Ready W) ∧ ∀ i j (h : i < j), (X i).Link (X j) h := by
  let R {i j : κ} (h : i < j) (x : HistoryStage s Ω i) (y : HistoryStage s Ω j) :=
    x.Link y h ∧ y.Ready W
  have first (x : HistoryStage s Ω o) : x.Ready W :=
    ⟨fun l => l.1.elim fun j e => (e.not_ge (min j)).elim,
      fun j h => (h.not_ge (min j)).elim⟩
  have advance (i) (oi : o < i)
      (x : ∀ j, j < i → o ≤ j → HistoryStage s Ω j)
      (old : ∀ j (hj : j < i) (sj : o ≤ j) k (jk : j < k) (hk : k < i),
        R jk (x j hj sj) (x k hk (sj.trans jk.le))) :
      ∃ y : HistoryStage s Ω i, ∀ j (hj : j < i) (sj : o ≤ j), R hj (x j hj sj) y := by
    let Y (j : Set.Iio i) := x j.val j.property (min _)
    have b : History Y := by
      refine ⟨fun l k => lt_trans l k,fun {j k} h =>
        (old j.val j.property (min _) k.val h k.property).1,?_⟩
      intro j
      rcases (min j.val).eq_or_lt with e|e
      · intro u
        obtain ⟨k,l⟩ := u.1
        exact (l.not_ge (e.ge.trans (min k))).elim
      exact (old o oi le_rfl j.val e j.property).2.1
    obtain ⟨y,u,v⟩ := History.extend n room enough ⟨o,oi⟩ b
    exact ⟨y,fun j e _ => ⟨v ⟨j,e⟩,u⟩⟩
  obtain ⟨x,e,r⟩ := choose_thread R o (HistoryStage.repeatAt p o)
    (fun j _ => ⟨HistoryStage.repeatAt p j⟩) advance
  refine ⟨fun j => x j (min _),congrArg HistoryStage.now e,?_,
    fun i j l => (r i (min _) j l).1⟩
  intro j
  rcases (min j).eq_or_lt with h|h
  · subst j; exact first _
  exact (r o le_rfl j h).2


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
