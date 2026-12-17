import Mathlib.Data.Nat.Factorization.Basic
import InfinitaryCombinatorics.Partitions.WalkSlices
import InfinitaryCombinatorics.Principles.WalkOscillation

/-! From consecutive oscillation values to all countably many colours.
An interval of length 2^(k+1) contains an odd multiple of 2^k. The
recolouring is fixed in advance and works simultaneously on all domains. -/
namespace InfinitaryCombinatorics
open Set Cardinal PCF
universe u
variable {X : Type u}

namespace PairColoring

def HasRuns (c : PairColoring X ℕ) (s : Set X) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ i < n, a + i ∈ c.colorsOn s

theorem hit_factor (a k : ℕ) :
    ∃ i < 2 * 2^k, (a+i).factorization 2 = k := by
  let d := 2^k
  have pos : 0 < d := Nat.pow_pos (by decide)
  let q := a / (2*d)
  have lo : 2*d*q ≤ a := Nat.mul_div_le _ _
  have hi : a < 2*d*q + 2*d := by
    have eq : a % (2*d) + 2*d*q = a := Nat.mod_add_div _ _
    have := Nat.mod_lt a (show 0 < 2*d by omega)
    omega
  have odd (t : ℕ) : (2*d*t + d).factorization 2 = k := by
    rw [show 2*d*t + d = d * (2*t+1) by rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,
      Nat.mul_comm d 2],Nat.factorization_mul pos.ne' (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2*t+1 by omega),Nat.add_zero]
    exact Nat.factorization_pow_self Nat.prime_two
  by_cases h : a ≤ 2*d*q + d
  · refine ⟨2*d*q + d - a,show _ < 2*d by omega,?_⟩
    rw [Nat.add_sub_of_le h]
    exact odd q
  · refine ⟨2*d*(q+1) + d - a,?_,?_⟩
    · change _ < 2*d
      rw [Nat.mul_succ]
      omega
    rw [Nat.add_sub_of_le (show a ≤ 2*d*(q+1) + d by rw [Nat.mul_succ]; omega)]
    exact odd (q+1)

theorem HasRuns.recolor {c : PairColoring X ℕ} {s : Set X} (h : c.HasRuns s) :
    (c.recolor (fun n => n.factorization 2)).colorsOn s = Set.univ := by
  rw [colorsOn_recolor]
  apply eq_univ_of_forall
  intro k
  obtain ⟨a,ha⟩ := h (2 * 2^k)
  obtain ⟨i,hi,e⟩ := hit_factor a k
  exact ⟨_,ha i hi,e⟩

end PairColoring

namespace WalkRows
variable [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)

/-- A family of comparison functions on the original carrier. This
also accepts columns other than the natural-valued ρ₁. -/
noncomputable def oscColor (e : X → X → ℕ) : PairColoring X ℕ :=
  PairColoring.ofLT (fun i z _ => Oscillation.count (e i) (e z) (W.lower i z)) 0

theorem oscColor_rho1 (fin : W.FiniteCuts) {i z : X} (l : i < z) :
    (W.oscColor (fun a t => W.rho1 fin t a)).color i z = W.osc fin i z := by
  simp [oscColor,PairColoring.ofLT,l,osc]

theorem oscColor_all {μ : Cardinal.{u}} {e : X → X → ℕ}
    (runs : ∀ s : Set X, #s = μ → ∀ n : ℕ, ∃ a : ℕ, ∀ i < n,
      ∃ x ∈ s, ∃ z ∈ s, x < z ∧ Oscillation.count (e x) (e z) (W.lower x z) = a+i) :
    AllColors ((W.oscColor e).recolor (fun n => n.factorization 2)) μ := by
  intro s size k
  have h : (W.oscColor e).HasRuns s := by
    intro n
    obtain ⟨a,ha⟩ := runs s size n
    refine ⟨a,fun i hi => ?_⟩
    obtain ⟨x,hx,z,hz,l,eq⟩ := ha i hi
    exact ⟨x,hx,z,hz,l.ne,by simp [oscColor,PairColoring.ofLT,l,eq]⟩
  change k ∈ ((W.oscColor e).recolor (fun n => n.factorization 2)).colorsOn s
  rw [h.recolor]
  exact mem_univ _

end WalkRows

/-- Equivalent local test. Only arbitrarily long finite intervals of
values are requested, with starting points depending on the set and length. -/
theorem omegaTwo_runs_iff :
    ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ ↔
      ∃ c : PairColoring (Point (Order.succ (ℵ₁ : Cardinal.{0}))) ℕ,
        ∀ d ∈ CofinalityPoints (Point (Order.succ (ℵ₁ : Cardinal.{0}))) ℵ₁, ∀ a,
          a ⊆ Iio d → d ∈ PcfProject.StrictLimitPoints a → c.HasRuns a := by
  rw [omegaTwo_countable_iff]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun d hd a sub lim _ => ⟨0,fun i _ => ?_⟩⟩
    rw [h d hd a sub lim]
    exact mem_univ _
  rintro ⟨c,h⟩
  exact ⟨c.recolor (fun n => n.factorization 2),fun d hd a sub lim =>
    (h d hd a sub lim).recolor⟩

end InfinitaryCombinatorics
