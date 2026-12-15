import InfinitaryCombinatorics.PCF.LawThinning

/-!
# Simultaneous Fréchet values chosen by localization

The prescribed tests on the sites must be countable. The possible
lower cofinalities of the additional products may be uncountable.
Their values are chosen by thinning, not prescribed beforehand.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {X : Type v} [Countable X] {P : X → I → Prop}
  {E : Set I} {a : ℕ → I → Cardinal.{u}}

/-- Every added product has a true value on the ladder itself.
That common value also holds on every ultrafilter extending the
same Fréchet trace. -/
theorem simultaneous_frechet_minima
    (he : LawPositive (fun U => ∀ x, U.Eventually (P x)) E)
    (hne : ∀ U : Ideal I, U.IsUltrafilterDual → U.Eventually E →
      (∀ x, U.Eventually (P x)) → ∀ i, U ≠ Ideal.excludePoint i)
    (hr : ∀ n i, (a n i).IsRegular) (hp : ∀ n i, #I < a n i) :
    ∃ (e : ℕ → I) (b : ℕ → Cardinal.{u}), StrictMono e ∧ (∀ m, e m ∈ E) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      (∀ x, K.Eventually (P x)) ∧
      (∀ n, HasTrueCofinality (frame (a n) K) (length (b n))) ∧
      ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
        ∀ n, HasTrueCofinality (frame (a n) V) (length (b n)) := by
  classical
  obtain ⟨T,b,ht,hT,hval⟩ := he.refine_sequence hr hp
  choose U hu hP hU using fun n => (hT n).2
  obtain ⟨D,hd,hf⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ))
  let W := D.fubini U
  have hw : W.IsUltrafilterDual := hd.fubini U hu
  have hwp (x) : W.Eventually (P x) := D.eventually_of_forall fun n => hP n x
  have hwt (n) : W.Eventually (T n) := by
    have hle : D.Eventually fun m => n ≤ m := by
      apply hf
      apply (Ideal.finiteSet_small_iff _).mpr
      exact (Set.finite_lt_nat n).subset fun _ hm => lt_of_not_ge hm
    exact D.eventually_mono hle fun m hm =>
      (U m).eventually_mono (hU m) fun _ hi => ht hm hi
  have hwe : W.Eventually E := W.eventually_mono (hwt 0) fun _ hi => (hT 0).1 hi
  let Q : X ⊕ ℕ → I → Prop := Sum.elim P (fun n => T n)
  have hq : ∀ y, W.Eventually (Q y) := by
    rintro (x|n)
    · exact hwp x
    exact hwt n
  obtain ⟨e,hinc,he',hq'⟩ := increasing_trace hw (hne _ hw hwe hwp) hwe Q hq
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hv : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      ∀ n, HasTrueCofinality (frame (a n) V) (length (b n)) :=
    fun V hv hl n => hval n V hv (fun x => hl _ (hq' (.inl x))) (hl _ (hq' (.inr n)))
  exact ⟨e,b,hinc,he',fun x => hq' (.inl x),
    fun n => tcf_of_all_extensions (hr n) (hp n) hk (fun _ h' hl => hv _ h' hl n),hv⟩

end InfinitaryCombinatorics.PCF
