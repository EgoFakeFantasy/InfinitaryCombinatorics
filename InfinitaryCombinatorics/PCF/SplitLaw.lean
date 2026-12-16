import InfinitaryCombinatorics.PCF.SplitReflection

/-!
# Splitting a flattened Fubini law by the actual station address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

structure SplitLaw (J : Ideal I) (D : I → Ideal X) (E : Set I) (π : X → I) : Prop where
  proper : J.IsProper
  large : J.Eventually E
  inner : ∀ i ∈ E, (D i).IsProper
  cells : ∀ i ∈ E, (D i).Eventually fun x => π x = i

theorem SplitLaw.proper_flat (w : SplitLaw J D E π) : (J.fubini D).IsProper :=
  fun h => w.proper.not_eventually_false (J.eventually_mono
    (J.eventually_and w.large (show J.Eventually fun i => (D i).Small (fun _ => True) from h))
    fun i h => w.inner i h.1 h.2)

theorem SplitLaw.project (w : SplitLaw J D E π) : (J.fubini D).pushforward π = J := by
  apply Ideal.ext
  intro A
  constructor
  · intro h
    apply J.subset_small (J.eventually_and w.large
      (show J.Eventually fun i => (D i).Small (fun x => A (π x)) from h))
    intro i hi hh
    apply w.inner i hh.1
    exact (D i).subset_small ((D i).union_small hh.2 (w.cells i hh.1))
      fun x _ => or_iff_not_imp_right.mpr fun h' => (not_not.mp h').symm ▸ hi
  intro h
  apply J.eventually_mono (J.eventually_and w.large
    (show J.Eventually fun i => ¬ A i from J.subset_small h fun _ hx => not_not.mp hx))
  exact fun i hi => (D i).subset_small (w.cells i hi.1) fun x hx he => hi.2 (he ▸ hx)

end InfinitaryCombinatorics.PCF
