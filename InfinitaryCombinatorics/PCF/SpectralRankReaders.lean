import InfinitaryCombinatorics.PCF.GeneratorSystem
import InfinitaryCombinatorics.PCF.SpectralRanks
import InfinitaryCombinatorics.PCF.SpectralLocalRead

/-!
# Simultaneous scale cuts with no global incidence condition

Use the rank bound twice: to make a single history readable at every
test, and to dominate all the lower test codes at every higher
ultrafilter cofinality. The supports may overlap arbitrarily.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

/-- A single history serves all the tests, despite possibly unbounded
pointwise load on their supports. -/
theorem SeparatedRanks.read (sep : SeparatedRanks d)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (inj : Function.Injective d) (hb : ∀ x, Possible a (d x))
    (hg : ∀ x, Generates a (d x) (T x)) :
    ∃ e : ∀ x, Point (d x) → Section a, ∀ v : Section a,
      ∃ c : Section a, (∀ i, v i < c i) ∧ ∀ x, ∃ z,
        ((belowIdeal a (d x)).localize (· ∈ (T x))).Eventually fun i => e x z i = c i := by
  classical
  have prog (i) := hi.trans (hp i)
  have high (x) : δ < d x := by
    obtain ⟨i,h⟩ := (hb x).lower hr
    exact (hp i).trans_le h
  let J (x) := (belowIdeal a (d x)).localize (· ∈ (T x))
  let s (x) : PointwiseStrictScale (frame a (J x)) (length (d x)) :=
    Classical.choice ((carries_iff hr prog (hb x).1 _).mpr (hg x).small)
  choose e F read using fun x => read_local_cut hd hi (hb x).1 (high x) (s x)
  choose f hf using fun r : Section a => sep.bound hr prog inj hb (fun x => F x r)
  refine ⟨e,fun v => ?_⟩
  obtain ⟨r,c,hc,cl⟩ := continuous_history hr hd hp
    (fun _ _ t i => max (v i) (f t i))
  have step (t : Point δ) (i : I) : max (v i) (f (r t) i) < c i := by
    letI := Cardinal.noMaxOrder hd.aleph0_le
    obtain ⟨u,hu⟩ := exists_gt t
    exact (cl t u hu i).trans ((hc i).lt u)
  obtain ⟨t⟩ := point_nonempty hd
  refine ⟨c,fun i => (le_max_left _ _).trans_lt (step t i),fun x => read x r c hc ?_⟩
  intro j
  exact (belowIdeal a (d x)).subset_small (hf (r j) x) fun i h h' =>
    h.1 (h'.trans ((le_max_right _ _).trans_lt (step j i)))

/-- At an ultrafilter of cofinality θ the same bound simultaneously
handles each rank less than θ and every code at that rank. -/
theorem SeparatedRanks.diagonal (sep : SeparatedRanks d)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective d) (hb : ∀ x, Possible a (d x))
    (v : ∀ x, Point (d x) → Section a) :
    ∃ g : Section a, ∀ x z (U : Ideal I), U.IsUltrafilterDual →
      ∀ θ, HasTrueCofinality (frame a U) (length θ) → d x < θ →
      U.Eventually fun i => v x z i < g i := by
  choose H hH using fun x => progressive_directed hr hp (Order.succ (d x))
    (Point (d x)) ((mk_ord_toType _).trans_lt (Order.lt_succ _)) (v x)
  change D → Section a at H
  obtain ⟨g,hg⟩ := sep.bound hr hp inj hb H
  refine ⟨g,fun x z U hu θ ht h => ?_⟩
  have ev := positive_threshold a hu ht (Order.succ_le_of_lt h) _ (hH x z)
  have hw := positive_threshold a hu ht h.le _ (hg x)
  exact U.eventually_mono (U.eventually_and ev hw) fun _ hi => hi.1.1.trans_lt hi.2

end InfinitaryCombinatorics.PCF
