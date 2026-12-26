import Formalizations.CHBracket.TestsOverBase

/-!
# Prescribing all test results and retaining a perfect fibre

Finite extensions are chosen from an answer table. A choice therefore
varies locally constantly with the parameter. The bit at each old
length is reserved for the free input real.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace FibreTests
variable {f : A Λ → X → X}

namespace Splits
variable {V : Tests} {s : ℕ → ℕ} (h : Splits f V s)

omit [LinearOrder Λ] in
theorem comp {g : A Λ → A Λ} (c : Continuous g) (h : Splits f V s) :
    Splits (f ∘ g) V s :=
  ⟨h.growth,h.varies.comp ((c.comp continuous_fst).prodMk continuous_snd),
    fun _ _ => h.depends _ _,fun _ _ => h.both _ _⟩

def chooseWord {l m : ℕ} (t : Word l → Bool) (a : Word m) (b : Bool) : X :=
  if e : ∃ y, clip m y = a ∧ t (clip l y) = b then e.choose else default

def testTable (f : A Λ → X → X) (V : Tests) (s : ℕ → ℕ) (n : ℕ) (x : A Λ) :=
  fun w : Word (s (n+1)) => V n (f x (pad w))

omit [LinearOrder Λ] in
include h in
theorem valid (n x) (a : Word (s n+1)) b :
    let y := chooseWord (testTable f V s n x) a b
    clip (s n+1) y = a ∧ V n (f x y) = b := by
  have eq (y) : testTable f V s n x (clip (s (n+1)) y) = V n (f x y) :=
    (h.depends _ _ _ _ (Agree.pad_clip _ y)).symm
  have ok : ∃ y, clip (s n+1) y = a ∧ testTable f V s n x (clip (s (n+1)) y) = b := by
    obtain ⟨y,e,l⟩ := h.both n x a b
    exact ⟨y,e,(eq y).trans l⟩
  simp only [chooseWord,dite_eq_left ok]
  exact ⟨ok.choose_spec.1,(eq _).symm.trans ok.choose_spec.2⟩

variable (f V s) (w : A Λ → X)

def request (z : X) (k : ℕ) (d : Bool) : Word (k+1) :=
  clip (k+1) (Function.update z k d)

def state (x : A Λ) (y : X) : ℕ → X
  | 0 => default
  | n+1 => chooseWord (testTable f V s n x) (request (state x y n) (s n) (y n)) (w x n)

def result (x : A Λ) (y : X) : X := fun k => state f V s w x y (k+1) k

variable {f V s}

omit [LinearOrder Λ] in
include h in
theorem success (x y n) :
    Agree (s n) (state f V s w x y n) (state f V s w x y (n+1)) ∧
    state f V s w x y (n+1) (s n) = y n ∧ V n (f x (state f V s w x y (n+1))) = w x n := by
  obtain ⟨a,k⟩ := h.valid n x (request (state f V s w x y n) (s n) (y n)) (w x n)
  have e := Agree.of_clip a
  simp only [state]
  exact ⟨fun i hi => ((e _ (hi.trans (Nat.lt_succ_self _))).trans
    (Function.update_of_ne hi.ne _ _)).symm,
    (e _ (Nat.lt_succ_self _)).trans (Function.update_self _ _ _),k⟩

omit [LinearOrder Λ] in
include h in
theorem coherent (x y) {i j : ℕ} (l : i ≤ j) :
    Agree (s i) (state f V s w x y i) (state f V s w x y j) := by
  induction j, l using Nat.le_induction with
  | base => exact .refl _ _
  | succ j l ih => exact ih.trans ((h.success w x y j).1.shorten (h.growth.monotone l))

omit [LinearOrder Λ] in
include h in
theorem prefix_result (x y n) : Agree (s n) (state f V s w x y n) (result f V s w x y) := by
  intro i hi
  rcases le_total n (i+1) with l|l
  · exact h.coherent w x y l _ hi
  exact (h.coherent w x y l _ (lt_of_lt_of_le (Nat.lt_succ_self i) (h.growth.id_le _))).symm

omit [LinearOrder Λ] in
include h in
theorem realizes (x y) : answers V (f x (result f V s w x y)) = w x := by
  funext n
  exact (h.depends n x _ _ (h.prefix_result w x y (n+1))).symm.trans (h.success w x y n).2.2

omit [LinearOrder Λ] in
include h in
theorem injective (x) : Function.Injective (result f V s w x) := by
  have e (y n) : result f V s w x y (s n) = y n :=
    ((h.prefix_result w x y (n+1)) _ (h.growth (Nat.lt_succ_self n))).symm.trans
      (h.success w x y n).2.1
  exact fun _ _ eq => funext fun n => (e _ n).symm.trans ((congrFun eq _).trans (e _ n))

omit [LinearOrder Λ] in
include h in
theorem lip (x) {y z n} (e : Agree n y z) :
    Agree n (result f V s w x y) (result f V s w x z) := by
  have eq : state f V s w x y n = state f V s w x z n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [state,state,ih (e.shorten (Nat.le_succ _)),e n (Nat.lt_succ_self _)]
  have k := h.prefix_result w x y n
  rw [eq] at k
  exact (k.symm.trans (h.prefix_result w x z n)).shorten (h.growth.id_le n)

omit [LinearOrder Λ] in
include h in
theorem continuous (cw : Continuous w) :
    Continuous fun u : A Λ × X => result f V s w u.1 u.2 := by
  have flat (n) : Flat (fun u : A Λ × X => state f V s w u.1 u.2 n) := by
    induction n with
    | zero => exact flat_const _
    | succ n ih =>
      have t : Flat (testTable f V s n) := flat_pi fun e =>
        flat_of_discrete ((V n).continuous.comp (h.varies.comp
          (continuous_id.prodMk (continuous_const (y := pad e)))))
      intro u
      filter_upwards [ih u,t.comp continuous_fst u,
        flat_of_discrete ((continuous_apply n).comp continuous_snd) u,
        flat_of_discrete ((continuous_apply n).comp (cw.comp continuous_fst)) u] with v e a b k
      simp only [state,e,show testTable f V s n v.1 = testTable f V s n u.1 from a,
        show v.2 n = u.2 n from b,show w v.1 n = w u.1 n from k]
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun u => ?_
  exact continuousAt_const.congr ((flat (n+1) u).mono fun _ e => (congrFun e n).symm)

end Splits
end FibreTests

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
