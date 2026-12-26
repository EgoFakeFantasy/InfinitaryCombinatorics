import Formalizations.CHBracket.Address
import Formalizations.CHBracket.Schedule

/-!
# A presentation of iterated perfect conditions by triangular maps

Every input is a full tuple of addresses. Outputs through each cut
determine the inputs through that cut, and conversely. Within one
fibre we require that n input bits determine n output bits. This last
condition prevents the limit parameterization from losing information.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]

abbrev A (Λ : Type) := Λ → X

def Prev (i : Λ) (x y : A Λ) : Prop := ∀ j < i, x j = y j
def Same (i : Λ) (x y : A Λ) : Prop := ∀ j ≤ i, x j = y j

theorem Same.prev {i : Λ} {x y : A Λ} (h : Same i x y) : Prev i x y :=
  fun _ l => h _ l.le

theorem Prev.same {i : Λ} {x y : A Λ} (h : Prev i x y) (e : x i = y i) : Same i x y :=
  fun _ l => l.eq_or_lt.elim (fun eq => eq.symm ▸ e) (h _)

structure Tri (f : A Λ → A Λ) : Prop where
  cont : Continuous f
  atCut : ∀ {x y : A Λ} {i}, Same i (f x) (f y) ↔ Same i x y

structure ChartMap (f : A Λ → A Λ) : Prop extends Tri f where
  lip : ∀ {x y : A Λ} {i n}, Prev i x y → Agree n (x i) (y i) → Agree n (f x i) (f y i)

namespace Tri
variable {f g : A Λ → A Λ} {i : Λ} {x y : A Λ}

theorem prev (u : Tri f) : Prev i (f x) (f y) ↔ Prev i x y :=
  ⟨fun e j l => (u.atCut (i := j)).mp (fun k t => e k (t.trans_lt l)) j le_rfl,
    fun e j l => (u.atCut (i := j)).mpr (fun k t => e k (t.trans_lt l)) j le_rfl⟩

theorem apply (u : Tri f) (e : Same i x y) : f x i = f y i :=
  (u.atCut.mpr e) i le_rfl

theorem fiber (u : Tri f) (e : Prev i x y) : f x i = f y i ↔ x i = y i :=
  ⟨fun l => (u.atCut.mp ((u.prev.mpr e).same l)) i le_rfl,
    fun l => u.apply (e.same l)⟩

theorem inj (u : Tri f) : Function.Injective f := fun _ _ e =>
  funext fun i => (u.atCut (i := i)).mp (fun k _ => congrFun e k) i le_rfl

theorem comp (u : Tri f) (v : Tri g) : Tri (f ∘ g) where
  cont := u.cont.comp v.cont
  atCut := u.atCut.trans v.atCut

theorem factor (u : Tri f) (v : Tri g) {k : A Λ → A Λ} (e : ∀ x, f (k x) = g x) :
    Tri k where
  cont := (u.cont.isClosedEmbedding u.inj).isEmbedding.continuous_iff.mpr
    (show Continuous (f ∘ k) from (show f ∘ k = g from funext e).symm ▸ v.cont)
  atCut := by
    intro x y i
    rw [← u.atCut,e,e,v.atCut]

theorem build (cont : Continuous f)
    (fib : ∀ i x y, Prev i x y → (f x i = f y i ↔ x i = y i))
    [WellFoundedLT Λ] : Tri f where
  cont := cont
  atCut := by
    intro x y i
    constructor
    · intro e j hj
      induction j using WellFoundedLT.induction with
      | ind j ih => exact (fib _ _ _ (fun k l => ih k l (l.le.trans hj))).mp (e j hj)
    exact fun e j hj => (fib _ _ _ (fun k l => e k (l.le.trans hj))).mpr (e j hj)

end Tri

namespace ChartMap

theorem identity : ChartMap (id : A Λ → A Λ) where
  cont := continuous_id
  atCut := Iff.rfl
  lip _ e := e

theorem comp {f g : A Λ → A Λ} (u : ChartMap f) (v : ChartMap g) :
    ChartMap (f ∘ g) where
  toTri := u.toTri.comp v.toTri
  lip e h := u.lip (v.prev.mpr e) (v.lip e h)

end ChartMap

/-- Prefix a word, keeping the remaining infinitely many digits. -/
def prepend {n : ℕ} (w : Word n) (x : X) : X :=
  fun k => if h : k < n then w ⟨k,h⟩ else x (k-n)

def remove (n : ℕ) (x : X) : X := fun k => x (k+n)

namespace prepend
variable {n : ℕ} {w : Word n} {x y : X}

@[simp] theorem front (w : Word n) (x : X) : clip n (prepend w x) = w :=
  funext fun i => dite_eq_left i.isLt

@[simp] theorem back (w : Word n) (x : X) : remove n (prepend w x) = x := by
  funext i
  simp [remove,prepend]

@[simp] theorem inverse (x : X) : prepend (clip n x) (remove n x) = x := by
  funext i
  by_cases l : i < n
  · simp [prepend,clip,l]
  simp [prepend,remove,l,Nat.sub_add_cancel (le_of_not_gt l)]

theorem inj (w : Word n) : Function.Injective (prepend w) := fun _ _ e => by
  simpa using congrArg (remove n) e

theorem cont (w : Word n) : Continuous (prepend w) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i < n
  · simp only [prepend,dite_eq_left hi]
    exact continuous_const
  simp only [prepend,dite_eq_right hi]
  exact continuous_apply _

theorem lip (w : Word n) {m : ℕ} (u : Agree m x y) :
    Agree m (prepend w x) (prepend w y) := by
  intro i l
  by_cases hi : i < n
  · simp [prepend,hi]
  simp only [prepend,dite_eq_right hi,u _ (lt_of_le_of_lt (Nat.sub_le i n) l)]

end prepend


end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
