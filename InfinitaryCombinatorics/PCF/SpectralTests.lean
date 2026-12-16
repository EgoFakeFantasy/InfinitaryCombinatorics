import InfinitaryCombinatorics.PCF.SpectralRequests
import InfinitaryCombinatorics.PCF.SpectralHull

/-!
# Arbitrarily many inner labels and a small set of outer tests

Fix the supports to test before selecting the rows. The size bound
only counts the test supports and the original product, not its spectrum.
Witnessing rows are chosen after the adaptive projection has terminated.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X D : Type u} {L : Type v} {a : I → Cardinal.{u}}
  {k : X → Cardinal.{u}} {κ : Cardinal.{u}} {G : X → Set I}

/-- A local scale on every generator supplies a comparison with a
small error at every prescribed pair of sections above the rank. -/
theorem spectral_comparisons (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hk : ∀ x, Possible a (k x)) (hg : ∀ x, Generates a (k x) (G x)) :
    ∃ (rank : Section a → Section k) (f : ∀ x, Point (k x) → Section a),
      ∀ v : Section a × Section k, ∀ x, rank v.1 x < v.2 x →
        (belowIdeal a (k x)).Small (· ∈ (G x \ {i | v.1 i < f x (v.2 x) i} : Set I)) := by
  classical
  let J (x) := (belowIdeal a (k x)).localize (· ∈ (G x))
  let s (x) : PointwiseStrictScale (frame a (J x)) (length (k x)) :=
    Classical.choice ((carries_iff hr hp (hk x).1 _).mpr (hg x).small)
  choose rn hrank using fun v : Section a => fun x => (s x).cofinal v
  let rank : Section a → Section k := rn
  let f (x) : Point (k x) → Section a := (s x).seq
  refine ⟨rank,f,?_⟩
  intro v x h
  have ev : (J x).Eventually (fun i => v.1 i < f x (v.2 x) i) := by
    apply (J x).eventually_mono
      ((J x).eventually_and (hrank v.1 x) ((s x).increasing h))
    exact fun i hi => (show v.1 i ≤ f x (rank v.1 x) i from hi.1).trans_lt
      (lt_of_le_not_ge hi.2.1 hi.2.2)
  exact (belowIdeal a _).subset_small ev (fun _ hi => ⟨hi.2,hi.1⟩)

/-- For any κ tests there is a generating family on the *entire*
spectrum whose expansion preserves every threshold on those tests.
The strict tail hypothesis here is only on the original factors. -/
theorem spectral_tests_on_tail (hr : ∀ i, (a i).IsRegular)
    (hw : ℵ₁ ≤ κ) (hi : #I ≤ κ) (ha : ∀ i, Order.succ κ < a i)
    (hd : #D ≤ κ) (T : D → Set I) (b : L → Cardinal.{u})
    (hb : ∀ l, Possible a (b l)) :
    ∃ B : L → Set I, (∀ l, Generates a (b l) (B l)) ∧
      ∀ d τ, (belowIdeal a τ).Small (· ∈ (T d)) →
        (belowIdeal a τ).Small (· ∈ (spectralExpansion a b B (T d))) := by
  classical
  have hp (i) := hi.trans_lt ((Order.lt_succ _).trans (ha i))
  rcases isEmpty_or_nonempty I with he|he
  · have ne (l : L) : False := by
      obtain ⟨i,_⟩ := (hb l).lower hr
      exact he.false i
    refine ⟨fun _ => ∅,fun l => (ne l).elim,fun _ τ _ => ?_⟩
    exact (belowIdeal a τ).subset_small (belowIdeal a τ).empty_small fun i _ => (he.false i).elim
  obtain ⟨k,_,hall,hk⟩ := progressive_enumeration hr hp
  have hk' (x) := (hall _).mpr (mem_range_self x)
  choose G hg hu using fun x => ((hk x).1.unsplit_subset hr hp)
  have hg' (x) := (hg x).2
  obtain ⟨rank,f,hf⟩ := spectral_comparisons hr hp hk' hg'
  let A (v : Section a × Section k) (x) := {i | v.1 i < f x (v.2 x) i}
  have hκ := aleph0_lt_aleph_one.le.trans hw
  obtain ⟨C,hc,req⟩ := spectral_requests hr hp (fun _ => (hall _).mp) hg' hu hκ hd T A
  have high (x) : Order.succ κ < k x := by
    obtain ⟨i,h⟩ := (hk' x).lower hr
    exact (ha i).trans_le h
  obtain ⟨v,hv,proj⟩ := simultaneous_projection_on hr (fun x => (hk' x).1)
    (isRegular_succ hκ) (Order.lt_succ_iff.mpr hw) (Order.lt_succ_iff.mpr hi) ha high
    rank f C (fun l => Order.lt_succ_iff.mpr (hc l))
  choose n x hx hon htest using fun l =>
    req v (fun j y => hf _ _ (hv j y)) _ (hb l)
  choose W hW using fun l => progressive_generator hr hp (hb l)
  let B (l) := W l ∩ A (v (n l)) (x l)
  refine ⟨B,?_,?_⟩
  · intro l
    apply generator_of_ultra hr hp ((belowIdeal a _).subset_small (hW l).small inter_subset_left)
    intro U hU hτ
    have h₁ := (hU.small_or_compl_small _).resolve_left (ultra_generator hr hp (hW l) hU hτ)
    have h₂ : U.Eventually (· ∈ (A (v (n l)) (x l))) :=
      by_contra fun e => hon l ⟨U,hU,e,hτ⟩
    exact fun h => hU.not_small_and_compl_small _ ⟨h,U.eventually_and h₁ h₂⟩
  intro d τ hs
  let E := {y ∈ visited C v | OnSupport a (T d) (k y)}
  have hE : E ⊆ visited C v := fun _ hy => hy.1
  have size : #E ≤ κ := (mk_le_mk_of_subset hE).trans (visited_size C v hκ hc)
  apply (below_iff_onSupport hr).mpr
  intro θ hθ
  obtain ⟨ν,hν,hp'⟩ := proj E hE _ ℵ₀ θ ((completeOn_aleph0_iff hr).mpr hθ)
    (fun i => by
      obtain ⟨l,hl,h⟩ := i.property
      exact ⟨n l,x l,hx l,⟨mem_iUnion.mpr ⟨n l,hx l⟩,htest l d hl⟩,h.2⟩)
  have ht := CompleteOn.compose (S := T d) hr
    (fun i => size.trans_lt ((Order.lt_succ _).trans (ha i)))
    (fun y => (completeOn_aleph0_iff hr).mpr y.property.2) hp'
  exact hν.trans_lt ((below_iff_onSupport hr).mp hs _ ((completeOn_aleph0_iff hr).mp ht))

end InfinitaryCombinatorics.PCF
