import Formalizations.CHBracket.TreeValue
import Formalizations.CHBracket.HalfReading

/-!
# The perfect-tree name extracted from a chart

The prefix is the base condition. Only the earlier address and
the new binary real are relevant to the output in the next slot.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

open Trees

theorem prev_change (i : Λ) {x y : A Λ} (e : Prev i x y) (z w : X) :
    Prev i (Function.update x i z) (Function.update y i w) := by
  intro j hj
  rw [Function.update_of_ne hj.ne,Function.update_of_ne hj.ne,e j hj]

def fibre (p : Half D i t) : Fibre (↑i : WithTop Λ) where
  f x z := p.val.f (Function.update x i z) i
  cont := by
    apply (continuous_apply i).comp
    apply p.val.chart.cont.comp
    refine continuous_pi fun j => ?_
    by_cases e : j = i
    · subst j
      simp only [Function.update_self]
      exact continuous_snd
    simp only [Function.update_of_ne e]
    exact (continuous_apply j).comp continuous_fst
  early x y h := by
    funext z
    apply p.val.chart.apply
    exact (prev_change i (fun j l => h j (WithTop.coe_lt_coe.mpr l)) z z).same
      (by rw [Function.update_self,Function.update_self])
  inj x z w e := by
    have k := (p.val.chart.fiber (prev_change i (x := x) (fun _ _ => rfl) z w)).mp e
    rwa [Function.update_self,Function.update_self] at k
  lip x z w n e := by
    apply p.val.chart.lip (prev_change i (fun _ _ => rfl) z w)
    rwa [Function.update_self,Function.update_self]

theorem fibre_apply (a : Half D i t) (x y : A Λ) (e : Prev i x y) :
    (fibre a).f x (y i) = a.val.f y i := by
  apply a.val.chart.apply
  refine Prev.same (fun j l => ?_) (Function.update_self _ _ _)
  rw [Function.update_of_ne l.ne,e _ l]

def sacksName (a : Half D i t) : Step (Plan D (↑i : WithTop Λ)) :=
  (fibre a).name (through D i) (a.val.cut i)

theorem prefix_f (l : b.val.cut i ≤ a.val.cut i) (x : A Λ) :
    Prev i (a.val.f ((through D i).back l x)) (b.val.f x) := by
  intro j hj
  have e := congrFun (apply_pull ((through D i).mono l) x) j
  change ((a.val.cut i).cut ⊤).f _ j = ((b.val.cut i).cut ⊤).f x j at e
  have k := WithTop.coe_lt_coe.mpr hj
  rwa [cut_f _ (WithTop.coe_lt_top j),cut_f _ (WithTop.coe_lt_top j),
    cut_f _ k,cut_f _ k] at e

theorem sacks_mono : Monotone (sacksName (D := D) (i := i) (t := t)) := by
  intro b a l
  have k : b.val.cut i ≤ a.val.cut i := cut_mono l _
  refine ((fibre b).compare (through D i) (fibre a) k).mpr fun x z => ?_
  let y := Function.update x i z
  let u := pull (show b.val ≤ a.val from l) y
  have e : a.val.f u = b.val.f y := apply_pull _ _
  refine ⟨u i,(fibre_apply a _ u ?_).trans (congrFun e i)⟩
  apply a.val.chart.prev.mp
  rw [e]
  have prev : Prev i (b.val.f x) (b.val.f y) :=
    b.val.chart.prev.mpr fun j hj => (Function.update_of_ne hj.ne _ _).symm
  exact fun j hj => (prefix_f (a := a) (b := b) k x j hj).trans (prev _ hj)

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
