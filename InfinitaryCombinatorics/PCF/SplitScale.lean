import InfinitaryCombinatorics.PCF.SplitLaw

/-!
# Cofinal embedding over the very same flattened product
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

/-- No assumption that the outer law is an ultrafilter, and no
uniform lower bound on the size of the coordinates. -/
theorem SplitLaw.order (w : SplitLaw J D E π)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (ht : ∀ i ∈ E, HasTrueCofinality (frame b (D i)) (length (a i))) :
    ∃ Φ, SplitOrder J (J.fubini D) a b Φ := by
  classical
  let defaultRow : Section b := fun x => Classical.choice (point_nonempty (hb x))
  have hh (i) : ∃ s : Point (a i) → Section b, i ∈ E → RowScale (D i) s := by
    by_cases hi : i ∈ E
    · obtain ⟨s,hs⟩ := row_scale_exists hb (w.inner i hi) (ht _ hi)
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ => defaultRow,fun h => (hi h).elim⟩
  choose s hs using hh
  let Φ (y : Section a) : Section b := fun x => s (π x) (y (π x)) x
  have eq (i) (hi : i ∈ E) (y : Section a) :
      (D i).Eventually fun x => Φ y x = s i (y i) x := by
    apply (D i).eventually_mono (w.cells i hi)
    intro x hx
    exact congrArg (fun l => s l (y l) x) hx
  refine ⟨Φ,fun y z => ⟨fun h => ?_,fun h => ?_⟩,fun z => ?_⟩
  · apply J.eventually_mono (J.eventually_and w.large h)
    rintro i ⟨hi,hy⟩
    apply (D i).eventually_mono ((D i).eventually_and (eq i hi y)
      ((D i).eventually_and ((hs i hi).inc hy) (eq i hi z)))
    exact fun _ h => h.1.trans_lt (h.2.1.trans_eq h.2.2.symm)
  · apply J.eventually_mono (J.eventually_and w.large h)
    rintro i ⟨hi,hlt⟩
    have hl : (D i).Eventually fun x => s i (y i) x < s i (z i) x :=
      (D i).eventually_mono ((D i).eventually_and (eq i hi y)
        ((D i).eventually_and hlt (eq i hi z))) fun _ h =>
        h.1.symm.trans_lt (h.2.1.trans_eq h.2.2)
    rcases lt_trichotomy (y i) (z i) with h|h|h
    · exact h
    · exact ((w.inner _ hi).not_eventually_of_forall_not
        (fun x hh => hh.ne (congrArg (fun u => s i u x) h)) hl).elim
    exact ((w.inner _ hi).not_eventually_false ((D i).eventually_mono
      ((D i).eventually_and hl ((hs i hi).inc h)) fun _ h => h.1.not_ge h.2.le)).elim
  have hx (i) : ∃ u : Point (a i), i ∈ E → (D i).Eventually fun x => z x < s i u x := by
    by_cases hi : i ∈ E
    · obtain ⟨u,hu⟩ := (hs i hi).cofinal z
      exact ⟨u,fun _ => hu⟩
    exact ⟨Classical.choice (point_nonempty (ha i)),fun h => (hi h).elim⟩
  choose y hy using hx
  refine ⟨y,J.eventually_mono w.large fun i hi => ?_⟩
  exact (D i).eventually_mono ((D i).eventually_and (hy i hi) (eq i hi y))
    fun _ h => h.1.trans_eq h.2.symm

end InfinitaryCombinatorics.PCF
