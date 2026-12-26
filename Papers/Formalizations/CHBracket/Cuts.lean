import Formalizations.CHBracket.Plan

/-!
# Exact restrictions to arbitrary ordinal cuts

To restrict at t, keep precisely the coordinates below t, using
the identity on all later addresses and no later payments.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

def trim (t : WithTop Λ) (x y : A Λ) : A Λ :=
  fun i => if (i : WithTop Λ) < t then x i else y i

theorem trim_same {i : Λ} {x y : A Λ} (h : (i : WithTop Λ) < t) :
    Same i (trim t x y) x :=
  fun _ l => ite_eq_left ((WithTop.coe_le_coe.mpr l).trans_lt h)

theorem trim_cont {Y : Type} [TopologicalSpace Y] {f g : Y → A Λ}
    (u : Continuous f) (v : Continuous g) : Continuous fun x => trim t (f x) (g x) := by
  refine continuous_pi fun i => ?_
  by_cases l : (i : WithTop Λ) < t
  · simp only [trim,ite_eq_left l]
    exact (continuous_apply _).comp u
  simp only [trim,ite_eq_right l]
  exact (continuous_apply _).comp v

theorem trim_chart {f : A Λ → A Λ} (u : ChartMap f) :
    ChartMap fun x => trim t (f x) x where
  cont := trim_cont u.cont continuous_id
  atCut := by
    intro x y i
    constructor
    · intro e j l
      by_cases h : (j : WithTop Λ) < t
      · exact (u.atCut (i := j)).mp (fun k r => by
          have hk := (WithTop.coe_le_coe.mpr r).trans_lt h
          simpa only [trim,ite_eq_left hk] using e k (r.trans l)) _ le_rfl
      simpa only [trim,ite_eq_right h] using e j l
    intro e j l
    by_cases h : (j : WithTop Λ) < t
    · simp only [trim,ite_eq_left h]
      exact u.atCut.mpr e j l
    simp only [trim,ite_eq_right h,e j l]
  lip := by
    intro x y i n e a
    by_cases h : (i : WithTop Λ) < t
    · simpa only [trim,ite_eq_left h] using u.lip e a
    simpa only [trim,ite_eq_right h] using a

namespace Plan
variable (p : Plan D s)

def cut (t : WithTop Λ) : Plan D t where
  supp := {i | i ∈ p.supp ∧ (i : WithTop Λ) < t}
  small := p.small.mono fun _ e => e.1
  bounded _ e := e.2
  f := fun x => trim t (p.f x) x
  chart := trim_chart p.chart
  fixed i e x := by
    by_cases h : (i : WithTop Λ) < t
    · exact (ite_eq_left h).trans (p.fixed _ (fun l => e ⟨l,h⟩) x)
    exact ite_eq_right h
  dom := {a | a ∈ p.dom ∧ (a.1 : WithTop Λ) < t}
  count := p.count.mono fun _ e => e.1
  active a e := ⟨p.active a e.1,e.2⟩
  pay i ν := if (i : WithTop Λ) < t then p.pay i ν else fun _ => default
  unused i ν e x := by
    by_cases h : (i : WithTop Λ) < t
    · simp only [ite_eq_left h]
      exact p.unused i ν (fun l => e ⟨l,h⟩) x
    simp [h]
  early i ν x y e := by
    split
    · exact p.early i ν _ _ e
    rfl
  flat i ν := by
    split
    · exact p.flat i ν
    exact flat_const _

theorem cut_f {i : Λ} (l : (i : WithTop Λ) < t) (x : A Λ) : (p.cut t).f x i = p.f x i :=
  ite_eq_left l

theorem cut_pay {i : Λ} (l : (i : WithTop Λ) < t) (ν : OmegaOne) (x : A Λ) :
    (p.cut t).pay i ν x = p.pay i ν x := congrFun (ite_eq_left l) x

theorem cut_mono {q p : Plan D s} (le : q ≤ p) (t : WithTop Λ) : q.cut t ≤ p.cut t := by
  refine ⟨fun _ e => ⟨Extends.supp le e.1,e.2⟩,fun _ e => ⟨Extends.dom le e.1,e.2⟩,
    fun x => ⟨trim t (pull le x) x,?_,?_⟩⟩
  · funext i
    by_cases l : (i : WithTop Λ) < t
    · rw [cut_f _ l,cut_f _ l,p.chart.apply (trim_same l),apply_pull]
    simp only [cut,trim,ite_eq_right l]
  intro i ν e
  have l : (i : WithTop Λ) < t := e.2
  rw [cut_pay _ l,cut_pay _ l,p.early i ν _ _ (trim_same l),pay_pull le _ _ _ e.1]

@[simp] theorem cut_cut (l : t ≤ u) : (p.cut u).cut t = p.cut t := by
  apply Plan.ext
  · ext i
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans_le l⟩,e.2⟩⟩
  · funext x i
    by_cases e : (i : WithTop Λ) < t
    · rw [cut_f _ e,cut_f _ e,cut_f _ (e.trans_le l)]
    simp [cut,trim,e]
  · ext a
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans_le l⟩,e.2⟩⟩
  funext i ν x
  by_cases e : (i : WithTop Λ) < t
  · rw [cut_pay _ e,cut_pay _ e,cut_pay _ (e.trans_le l)]
  simp [cut,e]

@[simp] theorem cut_self : p.cut s = p := by
  apply Plan.ext
  · ext i
    exact ⟨And.left,fun e => ⟨e,p.bounded i e⟩⟩
  · funext x i
    by_cases e : (i : WithTop Λ) < s
    · exact cut_f _ e _
    exact (ite_eq_right e).trans (p.fixed i (fun h => e (p.bounded i h)) x).symm
  · ext a
    exact ⟨And.left,fun e => ⟨e,p.bounded _ (p.active a e)⟩⟩
  funext i ν x
  by_cases e : (i : WithTop Λ) < s
  · exact cut_pay _ e _ _
  simp [cut,e,p.unused i ν (fun h => e (p.bounded i (p.active _ h))) x]

theorem cut_onto (l : t ≤ s) : Function.Surjective (fun p : Plan D s => p.cut t) :=
  fun p => ⟨p.cut s,(p.cut_cut l).trans p.cut_self⟩

instance [OrderBot Λ] : Subsingleton (Plan D ⊥) where
  allEq p q := by
    have no (p : Plan D ⊥) (i) : i ∉ p.supp := fun h => not_lt_bot (p.bounded i h)
    have none (p : Plan D ⊥) (a) : a ∉ p.dom := fun h => no p _ (p.active a h)
    apply Plan.ext
    · exact (eq_empty_iff_forall_notMem.mpr (no p)).trans
        (eq_empty_iff_forall_notMem.mpr (no q)).symm
    · exact funext fun x => funext fun i => (p.fixed _ (no p _) x).trans (q.fixed _ (no q _) x).symm
    · exact (eq_empty_iff_forall_notMem.mpr (none p)).trans
        (eq_empty_iff_forall_notMem.mpr (none q)).symm
    exact funext fun i => funext fun ν => funext fun x =>
      (p.unused i ν (none p _) x).trans (q.unused i ν (none q _) x).symm

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
