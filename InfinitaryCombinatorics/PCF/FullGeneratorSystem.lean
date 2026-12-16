import InfinitaryCombinatorics.PCF.GeneratorRequests

/-!
# A closed transitive system on the original set with every spectral label

The transitivity implication is the one in Jech, *Singular cardinals
and the PCF theory*, Theorem 9.5: if an original coordinate belongs to
a generator, its generator is contained in that generator. Here the
outer label may be any possible cofinality. We do not infer nesting just
from membership of an external label in the spectrum of another support.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {δ : Cardinal.{u}}

/-- One generator for every cardinal label in the same universe.
Outside pcf(a) it is empty. Transitivity only reads actual members. -/
structure JechSystem (a : I → Cardinal.{u}) (B : Cardinal.{u} → Set I) : Prop where
  generates : ∀ τ, Generates a τ (B τ)
  closed : ∀ τ, pcfClosure a (B τ) = B τ
  transitive : ∀ τ, ∀ i ∈ B τ, B (a i) ⊆ B τ
  empty : ∀ τ, ¬ Possible a τ → B τ = ∅

variable {B : Cardinal.{u} → Set I}

theorem JechSystem.smooth (h : JechSystem a B) (b : X → Cardinal.{u}) :
    SmoothOn a b (B ∘ b) := by
  refine ⟨fun x => h.generates _,fun x y i hi e => ?_⟩
  exact (congrArg B e.symm).subset.trans (h.transitive _ i hi)

theorem JechSystem.mem_iff (h : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (τ : Cardinal.{u}) (i : I) : i ∈ B τ ↔ B (a i) ⊆ B τ :=
  ⟨h.transitive τ i,fun hs => hs ((h.generates _).fiber hr hp rfl)⟩

/-- Complete the system from a common V. A generator on an original
label is tied to V by equality, not merely up to the lower ideal. -/
theorem jech_of_cut_extensions (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (V : Set (Section a))
    (hB : SmoothOn a a (determined V))
    (hcl : ∀ i, pcfClosure a (determined V i) = determined V i)
    (he : ∀ τ, Possible a τ → CutExtension V τ) :
    ∃ C, JechSystem a C := by
  have ex (τ : Cardinal.{u}) : ∃ T, Generates a τ T ∧ pcfClosure a T = T ∧
      (∀ i ∈ T, determined V i ⊆ T) ∧ (∀ j, a j = τ → T = determined V j) ∧
      (¬ Possible a τ → T = ∅) := by
    by_cases h : τ ∈ range a
    · obtain ⟨i,rfl⟩ := h
      exact ⟨_,hB.generates i,hcl i,fun _ h => determined_trans h,
        fun j hj => hB.label_eq hr hp hj.symm,
        fun hn => (hn (possible_coordinate a hr i)).elim⟩
    by_cases hτ : Possible a τ
    · obtain ⟨T,hT,ht,hw⟩ := he τ hτ
      exact ⟨T,hT,ht,hw,fun j hj => (h ⟨j,hj⟩).elim,fun hn => (hn hτ).elim⟩
    refine ⟨∅,fun T => ?_,?_,fun _ hi => hi.elim,fun j hj => (h ⟨j,hj⟩).elim,fun _ => rfl⟩
    · rw [no_jump_indexed hr hτ,diff_empty]
    exact eq_empty_of_forall_notMem fun _ ⟨U,_,hn,_⟩ => hn U.empty_small
  choose C hg hc ht heq hempty using ex
  refine ⟨C,hg,hc,fun τ i hi => ?_,hempty⟩
  rw [heq _ i rfl]
  exact ht _ i hi

/-- A single history, no progressivity assumption on the spectrum.
The request for extensions is fixed separately at each potential pair
before that history is chosen. -/
theorem jech_above (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ B, JechSystem a B := by
  classical
  have hp (i : I) : #I < a i := hi.trans (ha i)
  obtain ⟨A,hA⟩ := closed_generators_for hr hp a
  let J (j : I) := (belowIdeal a (a j)).localize (· ∈ (A j))
  have pos (j S) : OnSupport a S (a j) → ¬ (J j).Small (· ∈ S) :=
    (support_test hr hp (hA j).1).mp
  have sc (j) : Nonempty (PointwiseStrictScale (frame a (J j)) (length (a j))) :=
    (carries_iff hr hp (hr j) _).mpr (hA j).1.small
  let s (j) := Classical.choice (sc j)
  obtain ⟨e,he⟩ := simultaneous_read_with_history hr hd hu hi ha s
  let V (v w : Section a) : Set (Section a) :=
    {c | (∀ j, LeastAt s j (c j) c) ∧
      ∀ j i, v i < (s j).seq (w j) i → e j (c j) i = c i}
  choose seed hseed using fun v w => determined_bound hr hp (V v w)
  choose F hF using fun v w =>
    all_cut_extensions_request hr hd hi ha pos (s := s) (V := V v w) (fun _ h => h.1)
  obtain ⟨v,w,c,⟨r,hc,t,ht⟩,hls,hvw,heq⟩ :=
    he fun v w z i => max (seed v w i) (F v w z i)
  have hcv : c ∈ V v w := ⟨hls,heq⟩
  have hsmall := hseed v w c hcv (fun i => (le_max_left _ _).trans_lt (ht t le_rfl i))
  have gen (j) : Generates a (a j) (determined (V v w) j) := by
    apply (hA j).1.replace _ (hsmall j)
    apply (belowIdeal a (a j)).subset_small (hvw j)
    intro i h
    refine ⟨fun hh => h.2 ?_,h.1⟩
    intro x hx y hy eq
    rw [← hx.2 j i hh,← hy.2 j i hh,eq]
  exact jech_of_cut_extensions hr hp (V v w)
    (SmoothOn.of_transitive hr hp gen fun _ _ h => determined_trans h)
    (determined_closed hr pos (s := s) (V := V v w) fun _ h => h.1)
    (hF v w r c hc ⟨t,fun u hu i => (le_max_right _ _).trans_lt (ht u hu i)⟩ hcv)

end InfinitaryCombinatorics.PCF
