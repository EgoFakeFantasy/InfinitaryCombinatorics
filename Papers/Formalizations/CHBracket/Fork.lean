import Formalizations.CHBracket.Neighborhood

/-!
# Joining all successors at one protected coordinate

The child used at the input x is the one labelled by the first n
digits of x at k. Crucially, it is evaluated at x itself. This keeps
the 1-Lipschitz requirement above the split even when the child is
an arbitrary strengthening of the prescribed face.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {k : Λ} {n : ℕ} {p : Full D}

def which (k : Λ) (n : ℕ) (x : A Λ) := clip n (x k)

structure Fork (p : Full D) (k : Λ) (n : ℕ) where
  branch : Word n → Full D
  sub : ∀ w, branch w ≤ p.part {k} (fun _ => w)
  common : ∀ w v, (branch w).cut k = (branch v).cut k

namespace Fork
open Plan
variable (B : Fork p k n)

theorem le (w : Word n) : B.branch w ≤ p := (B.sub w).trans (part_le _ _ _)

theorem earlier_supp (v w : Word n) {i : Λ} (l : i < k) (e : i ∈ (B.branch v).supp) :
    i ∈ (B.branch w).supp := by
  have h : i ∈ ((B.branch v).cut k).supp := ⟨e,WithTop.coe_lt_coe.mpr l⟩
  rw [B.common v w] at h
  exact h.1

theorem earlier_dom (v w : Word n) {i : Λ} (l : i < k) (ν : OmegaOne)
    (e : (i,ν) ∈ (B.branch v).dom) : (i,ν) ∈ (B.branch w).dom := by
  have h : (i,ν) ∈ ((B.branch v).cut k).dom := ⟨e,WithTop.coe_lt_coe.mpr l⟩
  rw [B.common v w] at h
  exact h.1

theorem earlier_f (v w : Word n) {i : Λ} (l : i < k) (x : A Λ) :
    (B.branch v).f x i = (B.branch w).f x i := by
  have e := WithTop.coe_lt_coe.mpr l
  rw [← cut_f _ e,B.common v w,cut_f _ e]

theorem earlier_pay (v w : Word n) {i : Λ} (l : i < k) (ν : OmegaOne) (x : A Λ) :
    (B.branch v).pay i ν x = (B.branch w).pay i ν x := by
  have e := WithTop.coe_lt_coe.mpr l
  rw [← cut_pay _ e,B.common v w,cut_pay _ e]

def result (x : A Λ) := (B.branch (which k n x)).f x
def change (x : A Λ) := pull (B.le (which k n x)) x

theorem result_cont : Continuous B.result := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact ((B.branch (which k n x)).chart.cont.continuousAt (x := x)).congr
    ((digit_flat k n x).mono fun y e =>
      show (B.branch (which k n x)).f y = B.result y by
        unfold result; rw [show which k n y = which k n x from e])

theorem from_parent (x : A Λ) : p.f (B.change x) = B.result x := apply_pull _ _

theorem earlier_change {x y : A Λ} (e : Prev k x y) : Prev k (B.change x) (B.change y) := by
  apply p.chart.prev.mp
  rw [B.from_parent,B.from_parent]
  intro i l
  exact (B.earlier_f _ (which k n y) l x).trans
    (((B.branch _).chart.prev.mpr e) i l)

theorem first (x : A Λ) : clip n (B.change x k) = clip n (x k) :=
  fits_of_part (B.sub (which k n x)) x k (Finset.mem_singleton_self _)

theorem result_chart [WellFoundedLT Λ] : ChartMap B.result where
  toTri := by
    apply Tri.build B.result_cont
    intro i x y e
    rcases lt_trichotomy i k with l|l|l
    · unfold result
      rw [B.earlier_f _ (which k n y) l]
      exact (B.branch _).chart.fiber e
    · subst i
      constructor
      · intro h
        have he := (p.chart.fiber (B.earlier_change e)).mp
          (by rw [B.from_parent,B.from_parent,h])
        have eq : which k n x = which k n y :=
          (B.first x).symm.trans ((congrArg (clip n) he).trans (B.first y))
        unfold result at h
        rw [eq] at h
        exact ((B.branch _).chart.fiber e).mp h
      intro h
      simp only [result,which,h]
      exact (B.branch _).chart.apply (e.same h)
    unfold result which
    rw [e _ l]
    exact (B.branch _).chart.fiber e
  lip := by
    intro x y i m e h
    rcases lt_trichotomy i k with l|l|l
    · unfold result
      rw [B.earlier_f _ (which k n y) l]
      exact (B.branch _).chart.lip e h
    · subst i
      rcases le_total n m with le|le
      · unfold result which
        rw [(h.shorten le).clip_eq]
        exact (B.branch _).chart.lip e h
      rw [← B.from_parent,← B.from_parent]
      exact p.chart.lip (B.earlier_change e)
        (((Agree.of_clip (B.first x)).shorten le).trans
          (h.trans ((Agree.of_clip (B.first y)).shorten le).symm))
    unfold result which
    rw [e _ l]
    exact (B.branch _).chart.lip e h

variable [WellFoundedLT Λ]

def join : Full D where
  supp := ⋃ w, (B.branch w).supp
  small := countable_iUnion fun w => (B.branch w).small
  bounded _ _ := WithTop.coe_lt_top _
  f := B.result
  chart := B.result_chart
  fixed i e x := (B.branch _).fixed i (fun h => e (mem_iUnion.mpr ⟨_,h⟩)) x
  dom := ⋃ w, (B.branch w).dom
  count := countable_iUnion fun w => (B.branch w).count
  active a h := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨w,(B.branch _).active a hw⟩
  pay i ν x := (B.branch (which k n x)).pay i ν x
  unused i ν e x := (B.branch _).unused i ν (fun h => e (mem_iUnion.mpr ⟨_,h⟩)) x
  early i ν x y e := by
    by_cases l : i < k
    · rw [B.earlier_pay _ (which k n y) l]
      exact (B.branch _).early _ _ _ _ e
    unfold which
    rw [e k (le_of_not_gt l)]
    exact (B.branch _).early _ _ _ _ e
  flat i ν x := by
    refine ((digit_flat k n x).and ((B.branch (which k n x)).flat i ν x)).mono fun y e => ?_
    change (B.branch (which k n y)).pay i ν y = _
    rw [show which k n y = which k n x from e.1]
    exact e.2

theorem join_le : B.join ≤ p := by
  refine ⟨(Extends.supp (B.le default)).trans (subset_iUnion (fun w => (B.branch w).supp) default),
    (Extends.dom (B.le default)).trans (subset_iUnion (fun w => (B.branch w).dom) default),
    fun x => ⟨B.change x,B.from_parent x,fun i ν e => ?_⟩⟩
  exact pay_pull (B.le (which k n x)) x i ν e

theorem cut_join (w : Word n) : B.join.cut k = (B.branch w).cut k := by
  apply Plan.cut_eq
  · intro i l
    constructor
    · intro e
      obtain ⟨v,hv⟩ := mem_iUnion.mp e
      exact B.earlier_supp _ _ (WithTop.coe_lt_coe.mp l) hv
    exact fun h => mem_iUnion.mpr ⟨w,h⟩
  · exact fun _ l x => B.earlier_f _ _ (WithTop.coe_lt_coe.mp l) x
  · intro i l ν
    constructor
    · intro e
      obtain ⟨v,hv⟩ := mem_iUnion.mp e
      exact B.earlier_dom _ _ (WithTop.coe_lt_coe.mp l) ν hv
    exact fun h => mem_iUnion.mpr ⟨w,h⟩
  exact fun _ l ν x => B.earlier_pay _ _ (WithTop.coe_lt_coe.mp l) ν x

end Fork

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
