import Formalizations.CHBracket.Cuts
import Formalizations.CHBracket.Rows

/-!
# Replacing a prefix and recovering the exact projection

A later tree has to be evaluated at the old address corresponding to
the new prefix. Merely joining the two lists of coordinates would not
preserve dependent collapse values.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

theorem cut_eq {p q : Plan D s}
    (support : ∀ i : Λ, (i : WithTop Λ) < t → (i ∈ p.supp ↔ i ∈ q.supp))
    (values : ∀ i : Λ, (i : WithTop Λ) < t → ∀ x, p.f x i = q.f x i)
    (slots : ∀ i : Λ, (i : WithTop Λ) < t → ∀ ν, ((i,ν) ∈ p.dom ↔ (i,ν) ∈ q.dom))
    (payments : ∀ i : Λ, (i : WithTop Λ) < t → ∀ ν x, p.pay i ν x = q.pay i ν x) :
    p.cut t = q.cut t := by
  apply Plan.ext
  · ext i
    exact ⟨fun e => ⟨(support i e.2).mp e.1,e.2⟩,fun e => ⟨(support i e.2).mpr e.1,e.2⟩⟩
  · funext x i
    by_cases h : (i : WithTop Λ) < t
    · rw [cut_f _ h,cut_f _ h,values _ h]
    simp [cut,trim,h]
  · ext a
    exact ⟨fun e => ⟨(slots _ e.2 _).mp e.1,e.2⟩,fun e => ⟨(slots _ e.2 _).mpr e.1,e.2⟩⟩
  funext i ν x
  by_cases h : (i : WithTop Λ) < t
  · rw [cut_pay _ h,cut_pay _ h,payments _ h]
  simp [cut,h]

variable {p : Plan D s} {q : Plan D t} (le : q ≤ p.cut t)

theorem splice_first (x : A Λ) {i : Λ} (h : (i : WithTop Λ) < t) :
    p.f (pull le x) i = q.f x i := by
  rw [← p.cut_f h,apply_pull]

theorem splice_chart : ChartMap (p.f ∘ pull le) where
  toTri := p.chart.toTri.comp (tri_pull le)
  lip := by
    intro x y i n e a
    by_cases h : (i : WithTop Λ) < t
    · simp only [Function.comp_apply,splice_first le _ h]
      exact q.chart.lip e a
    refine p.chart.lip ((tri_pull le).prev.mpr e) ?_
    have no : i ∉ q.supp := fun l => h (q.bounded i l)
    rwa [pull_fixed le no,pull_fixed le no]

def splice (l : t ≤ s) : Plan D s where
  supp := p.supp ∪ q.supp
  small := p.small.union q.small
  bounded i e := e.elim (p.bounded i) (fun h => (q.bounded i h).trans_le l)
  f := p.f ∘ pull le
  chart := splice_chart le
  fixed i e x := (p.fixed i (fun h => e (.inl h)) _).trans
    (pull_fixed le (fun h => e (.inr h)) x)
  dom := p.dom ∪ q.dom
  count := p.count.union q.count
  active a h := h.elim (fun e => .inl (p.active a e)) (fun e => .inr (q.active a e))
  pay i ν := if (i : WithTop Λ) < t then q.pay i ν else p.pay i ν ∘ pull le
  unused i ν e x := by
    split
    · exact q.unused i ν (fun h => e (.inr h)) x
    exact p.unused i ν (fun h => e (.inl h)) _
  early i ν x y e := by
    split
    · exact q.early i ν x y e
    exact p.early i ν _ _ ((tri_pull le).atCut.mpr e)
  flat i ν := by
    split
    · exact q.flat i ν
    exact (p.flat i ν).comp (tri_pull le).cont

theorem splice_le (l : t ≤ s) : splice le l ≤ p := by
  refine ⟨subset_union_left,subset_union_left,fun x => ⟨pull le x,rfl,fun i ν e => ?_⟩⟩
  by_cases h : (i : WithTop Λ) < t
  · simp only [splice,ite_eq_left h]
    rw [← p.cut_pay h,pay_pull le _ _ _ ⟨e,h⟩]
  simp [splice,h]

@[simp] theorem cut_splice (l : t ≤ s) : (splice le l).cut t = q := by
  apply Plan.ext
  · ext i
    exact ⟨fun e => e.1.elim (fun h => Extends.supp le ⟨h,e.2⟩) id,
      fun e => ⟨.inr e,q.bounded i e⟩⟩
  · funext x i
    by_cases h : (i : WithTop Λ) < t
    · rw [cut_f _ h]
      exact splice_first le x h
    exact (ite_eq_right h).trans (q.fixed i (fun e => h (q.bounded i e)) x).symm
  · ext a
    exact ⟨fun e => e.1.elim (fun h => Extends.dom le ⟨h,e.2⟩) id,
      fun e => ⟨.inr e,q.bounded _ (q.active a e)⟩⟩
  funext i ν x
  by_cases h : (i : WithTop Λ) < t
  · simp [cut,splice,h]
  simp [cut,h,q.unused i ν (fun e => h (q.bounded i (q.active _ e))) x]

theorem projection (l : t ≤ s) :
    IsProjection (fun p : Plan D s => p.cut t) where
  mono _ _ h := cut_mono h _
  dense p := by
    obtain ⟨q,hq⟩ := cut_onto l p
    exact ⟨q,hq.le⟩
  lift _ _ h := ⟨splice h l,splice_le h l,(cut_splice h l).le⟩

end Plan

def system (D : Λ → Type) [∀ i, Inhabited (D i)] : System.{0} (WithTop Λ) where
  P := Plan D
  ord _ := inferInstance
  cut {_ _} _ p := p.cut _
  proj l := Plan.projection l
  refl _ := Plan.cut_self _
  comp l _ p := p.cut_cut l

theorem exactCut (D : Λ → Type) [∀ i, Inhabited (D i)] : (system D).Exact :=
  fun l _ _ h => ⟨Plan.splice h l,Plan.splice_le h l,Plan.cut_splice h l⟩

theorem ontoCut (D : Λ → Type) [∀ i, Inhabited (D i)] : (system D).Onto :=
  fun l => Plan.cut_onto l

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
