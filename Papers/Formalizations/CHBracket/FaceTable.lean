import Formalizations.CHBracket.PrefixOrder
import Formalizations.CHBracket.BasePaste
import Formalizations.CHBracket.JointRead

/-!
# Amalgamating tails assigned on a finite front

All the protected coordinates precede the cut. On each face remove
its address prefix before applying the chosen continuation. This
recovers the original chart up to the cut, so the resulting map is
triangular even if two faces have unrelated tails.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

structure Table (p : Full D) (s t : WithTop Λ) (S : Finset Λ) (n : ℕ) where
  bound : ∀ i ∈ S, (i : WithTop Λ) < s
  used : ↑S ⊆ p.supp
  row : Assignment S n → Plan D t
  prior : ∀ a, (row a).cut s = (face S a p).cut s

namespace Table
variable (T : Table p s t S n)

def out (x : A Λ) := (T.row (pattern S n x)).f (untag S n x)

def payment (i : Λ) (ν : OmegaOne) (x : A Λ) :=
  (T.row (pattern S n x)).pay i ν (untag S n x)

theorem first {i : Λ} (hi : (i : WithTop Λ) < s) (x : A Λ) : T.out x i = p.f x i := by
  unfold out
  rw [← cut_f _ hi,T.prior,cut_f _ hi]
  exact congrArg (fun y => p.f y i) (pattern_fits S n x).inverse

theorem paid {i : Λ} (hi : (i : WithTop Λ) < s) (ν : OmegaOne) (x : A Λ) :
    T.payment i ν x = p.pay i ν x := by
  unfold payment
  rw [← cut_pay _ hi,T.prior,cut_pay _ hi]
  exact congrArg (p.pay i ν) (pattern_fits S n x).inverse

include T in
theorem late {i : Λ} (hi : ¬ (i : WithTop Λ) < s) {x y : A Λ} (h : Prev i x y) :
    pattern S n x = pattern S n y ∧ Prev i (untag S n x) (untag S n y) ∧
      untag S n x i = x i ∧ untag S n y i = y i := by
  have old (j : ↥S) := WithTop.coe_lt_coe.mp ((T.bound j j.property).trans_le (le_of_not_gt hi))
  have no : i ∉ S := fun e => hi (T.bound _ e)
  exact ⟨funext fun j => congrArg (clip n) (h _ (old j)),fun j l => by simp [untag,h _ l],
    ite_eq_right no,ite_eq_right no⟩

theorem flow : Continuous T.out := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply (((T.row (pattern S n x)).chart.cont.comp (untag_cont S n)).continuousAt (x := x)).congr
  exact (pattern_flat S n x).mono fun y e => by simp only [out,e,Function.comp_apply]

theorem triangular [WellFoundedLT Λ] : ChartMap T.out where
  toTri := by
    apply Tri.build T.flow
    intro i x y e
    by_cases l : (i : WithTop Λ) < s
    · rw [T.first l,T.first l]
      exact p.chart.fiber e
    obtain ⟨h,m,x',y'⟩ := T.late l e
    unfold out
    rw [h,(T.row _).chart.fiber m,x',y']
  lip := by
    intro x y i m e u
    by_cases l : (i : WithTop Λ) < s
    · rw [T.first l,T.first l]
      exact p.chart.lip e u
    obtain ⟨h,k,x',y'⟩ := T.late l e
    unfold out
    rw [h]
    exact (T.row _).chart.lip k (by rwa [x',y'])

theorem local_pay (i : Λ) (ν : OmegaOne) : Flat (T.payment i ν) := by
  intro x
  filter_upwards [pattern_flat S n x,
    ((T.row (pattern S n x)).flat i ν).comp (untag_cont S n) x] with y e k
  unfold payment
  rw [e]
  exact k

theorem early_pay (i : Λ) (ν : OmegaOne) (x y : A Λ) (e : Same i x y) :
    T.payment i ν x = T.payment i ν y := by
  by_cases l : (i : WithTop Λ) < s
  · rw [T.paid l,T.paid l]
    exact p.early _ _ _ _ e
  obtain ⟨h,k,x',y'⟩ := T.late l e.prev
  unfold payment
  rw [h]
  exact (T.row _).early _ _ _ _ (k.same (by rw [x',y',e _ le_rfl]))

end Table

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
