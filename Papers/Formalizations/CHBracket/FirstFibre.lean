import Formalizations.CHBracket.Program
import Formalizations.CHBracket.LocalChart
import Formalizations.CHBracket.TrimFamily

/-!
# The selector is an actual raw Sacks real

A single sequence of ground tests works after every further change
of ground chart, for every continuously read target real. All other
tail coordinates and all payments are pulled back as well.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

open FibreTests
variable [OrderBot Γ]

def firstMap (p : Family D E ⊤) (x : A Λ) (a : X) : X :=
  (p.tail x).f (fun _ => a) ⊥

theorem firstMap_value (p : Family D E ⊤) (x : A Λ) (y : A Γ) :
    (p.tail x).f y ⊥ = p.firstMap x (y ⊥) :=
  (p.tail x).chart.apply (i := ⊥) (fun _ h => by rw [le_bot_iff.mp h])

theorem perfect_map (p : Family D E ⊤) : PerfectMap p.firstMap where
  co := (continuous_apply ⊥).comp (p.cont.comp
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))
  inj x _ _ e := ((p.tail x).chart.fiber (i := ⊥) (fun _ t => (not_lt_bot t).elim)).mp e
  lip x _ _ _ e := (p.tail x).chart.lip (i := ⊥) (fun _ t => (not_lt_bot t).elim) e

omit [OrderBot Γ] in
theorem lift_output (l : q ≤ p) (e : q.base = p.base) (x y) :
    (q.tail x).f y = (p.tail x).f (liftAddr l x y) := by
  have eq : pull (base_mono l) x = x :=
    p.base.chart.inj (by rw [apply_pull,e])
  exact (apply_pull (tail_mono l x) y).symm.trans
    (congrArg (fun z => (p.tail z).f (liftAddr l x y)) eq)

theorem impose {V : Tests} {s : ℕ → ℕ} (h : FibreTests.Splits p.firstMap V s)
    (u : A Λ → X) (co : Continuous u) : ∃ q ≤ p, q.base = p.base ∧
      ∀ x y, answers V ((q.tail x).f y ⊥) = u x := by
  let g := FibreTests.Splits.result p.firstMap V s u
  let f (x) : A Γ → A Γ := Coordinates.single (g x)
  have joint : Continuous (fun z : A Λ × A Γ => f z.1 z.2) := by
    apply continuous_pi
    intro i
    by_cases e : i = ⊥
    · subst i
      simp only [f,Coordinates.single,Function.update_self]
      exact (h.continuous u co).comp (continuous_fst.prodMk
        ((continuous_apply ⊥).comp continuous_snd))
    simp only [f,Coordinates.single,Function.update_of_ne e]
    exact (continuous_apply i).comp continuous_snd
  have chart (x) : ChartMap (f x) := by
    have c : Continuous (g x) := (h.continuous u co).comp (continuous_const.prodMk continuous_id)
    refine ⟨Coordinates.single_tri c (h.injective u x),?_⟩
    intro y z i n _ a
    by_cases e : i = ⊥
    · subst i
      simp only [f,Coordinates.single,Function.update_self]
      exact h.lip u x a
    simpa only [f,Coordinates.single,Function.update_of_ne e] using a
  obtain ⟨q,l,e,w⟩ := p.trim (countable_singleton (⊥ : Γ)) joint chart
    (fun _ _ k _ => Function.update_of_ne (mt mem_singleton_iff.mpr k) _ _)
  refine ⟨q,l,e,fun x y => ?_⟩
  rw [lift_output l e,w,firstMap_value]
  simp only [f,Coordinates.single,Function.update_self]
  exact h.realizes u x (y ⊥)

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem ground_tests (p : Family D E ⊤) :
    ∃ q ≤ p, ∃ V : Tests, ∀ d ≤ q.base, ∀ u : A Λ → X, Continuous u →
      ∃ r ≤ q, r.base = d ∧ ∀ x y, answers V ((r.tail x).f y ⊥) = u x := by
  obtain ⟨a,l,V,s,h⟩ := find_tests p.perfect_map p.base
  let q := p.rebase l
  have test : FibreTests.Splits q.firstMap V s := h
  refine ⟨q,rebase_le _,V,fun d k u co => ?_⟩
  have next : FibreTests.Splits (q.rebase k).firstMap V s := test.comp (tri_pull k).cont
  obtain ⟨r,sub,e,res⟩ := impose next u co
  exact ⟨r,sub.trans (rebase_le k),e,res⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
