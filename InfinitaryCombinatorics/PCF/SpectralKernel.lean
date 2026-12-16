import InfinitaryCombinatorics.PCF.UnsplitGenerators

/-!
# The diagonal obstruction to simultaneous spectral nesting

Outside of the tested list there is no bound on the number of
generators. Instead of choosing a new generator at each intersection,
take the intersection of *all* supporting cuts. It is automatically
nested. Its only possible failure is not generating its own level.

The obstruction below is one original ultrafilter and one map from
the original coordinates to strictly higher outer labels. In particular
it uses at most as many outer labels as there are factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a : I → Cardinal.{u}} {X : Type v}
  {b : X → Cardinal.{u}} {B : X → Set I} {x y : X}

/-- Intersect all supporting cuts at an inner label. -/
def spectralKernel (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) (y : X) : Set I :=
  {i | ∀ x, OnSupport a (B x) (b y) → i ∈ B x}

theorem spectralKernel_sub (h : OnSupport a (B x) (b y)) :
    spectralKernel a b B y ⊆ B x :=
  fun _ hi => hi x h

theorem spectralKernel_nested (h : OnSupport a (spectralKernel a b B x) (b y)) :
    spectralKernel a b B y ⊆ spectralKernel a b B x :=
  fun _ hi _ ht => hi _ (h.mono (spectralKernel_sub ht))

theorem spectralKernel_closed (hr : ∀ i, (a i).IsRegular)
    (hc : ∀ x, pcfClosure a (B x) = B x) (y) :
    pcfClosure a (spectralKernel a b B y) = spectralKernel a b B y := by
  refine Subset.antisymm (fun i hi x h => ?_) (subset_pcfClosure hr _)
  exact (hc x).subset ((show OnSupport a (spectralKernel a b B y) (a i) from hi).mono
    (spectralKernel_sub h))

/-- An obstruction involving just one outer choice per raw coordinate.
The choices may coincide. No bound on the whole set X is needed. -/
def SpectralLeak (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) (y : X) : Prop :=
  ∃ (U : Ideal I) (q : I → X), U.IsUltrafilterDual ∧
    HasTrueCofinality (frame a U) (length (b y)) ∧
    (∀ i, b y < b (q i) ∧ OnSupport a (B (q i)) (b y)) ∧
    U.Eventually fun i => i ∉ B (q i)

theorem SpectralLeak.not_generator (h : SpectralLeak a b B y)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ¬ Generates a (b y) (spectralKernel a b B y) := by
  obtain ⟨U,q,hu,ht,hq,he⟩ := h
  intro hg
  exact ultra_generator hr hp hg hu ht
    (U.subset_small he fun i hi hn => hn (hi _ (hq i).2))

/-- Restrict to the original generator at y before choosing violations.
Thus a witness can never be the tested label itself. -/
theorem spectralLeak_of_not_generator (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hg : ∀ x, Generates a (b x) (B x))
    (hb : Function.Injective b) (hy : Possible a (b y))
    (h : ¬ Generates a (b y) (spectralKernel a b B y)) :
    SpectralLeak a b B y := by
  classical
  have self : OnSupport a (B y) (b y) := by
    obtain ⟨_,U,hu,ht⟩ := hy
    exact ⟨U,hu,ultra_generator hr hp (hg _) hu ht,ht⟩
  have hs := (belowIdeal a _).subset_small (hg y).small
    (spectralKernel_sub (b := b) self)
  have hn := fun h => generator_of_ultra hr hp hs h
  have hn' : ¬ ∀ U : Ideal I, U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length (b y)) → ¬ U.Small (· ∈ (spectralKernel a b B y)) :=
    fun e => h (hn e)
  push Not at hn'
  obtain ⟨U,hu,ht,hsm⟩ := hn'
  let W := B y \ spectralKernel a b B y
  have he : U.Eventually (· ∈ W) := U.eventually_and
    ((hu.small_or_compl_small (· ∈ (B y))).resolve_left (ultra_generator hr hp (hg y) hu ht))
    (U.subset_small hsm fun _ hi => not_not.mp hi)
  have ex (i) (hi : i ∈ W) :
      ∃ x, b y < b x ∧ OnSupport a (B x) (b y) ∧ i ∉ B x := by
    have hy := hi.2
    simp only [spectralKernel,mem_setOf_eq] at hy
    push Not at hy
    obtain ⟨x,hs,hx⟩ := hy
    refine ⟨x,lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport hr).mp (hg x).small _ hs)) ?_,hs,hx⟩
    intro eq
    exact hx (hb eq ▸ hi.1)
  have hW : W.Nonempty := by
    by_contra hn
    exact hu.isProper (U.subset_small he fun i _ hi => hn ⟨i,hi⟩)
  choose f hf using fun i : W => ex i i.property
  let p (i : I) : W := if hi : i ∈ W then ⟨i,hi⟩ else ⟨hW.some,hW.some_mem⟩
  refine ⟨U,f ∘ p,hu,ht,fun i => ⟨(hf _).1,(hf _).2.1⟩,U.eventually_mono he ?_⟩
  intro i hi
  simpa only [Function.comp_apply,p,dif_pos (show i ∈ W from hi)] using
    (hf ⟨i,hi⟩).2.2

/-- Full, not merely coordinate-label, nesting. A simultaneous
choice exists iff unsplit generators can be chosen with no single
diagonal obstruction. Neither side assumes a bound on the spectrum. -/
theorem spectralSystem_iff_no_leak (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : Function.Injective b)
    (hall : ∀ τ, Possible a τ ↔ τ ∈ range b) :
    (∃ C, SpectralSystem a b C) ↔
      ∃ B, (∀ x, Generates a (b x) (B x)) ∧
        (∀ x, UnsplitSpectrum a (B x)) ∧ ∀ y, ¬ SpectralLeak a b B y := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,hB.generates,hB.unsplit hr hp (fun τ => (hall τ).mp),?_⟩
    rintro y ⟨U,q,hu,ht,hq,he⟩
    exact ultra_generator hr hp (hB.generates y) hu ht
      (U.subset_small he fun i hi hn => hn (hB.nested _ _ (hq i).2 hi))
  rintro ⟨B,hg,hu,hn⟩
  refine ⟨spectralKernel a b B,fun y => ?_,spectralKernel_closed hr
    (fun x => (hu x).closed hr),fun _ _ h => spectralKernel_nested h⟩
  exact by_contra fun h => hn y (spectralLeak_of_not_generator hr hp hg hb
    ((hall _).mpr (mem_range_self y)) h)

/-- We can start the diagonal test with no obstruction at *any*
member of a prescribed list. The original list of inner generators
is contained in the enlarged cuts whenever the corresponding label
is supported there. The enlarged generators need not themselves
satisfy these containments. -/
theorem unsplit_without_listed_leaks {L : Type u} {k : L → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic #L).Finite) (hk : ∀ t, Possible a (k t))
    (b : X → Cardinal.{u}) :
    ∃ B, (∀ x, Generates a (b x) (B x)) ∧ (∀ x, UnsplitSpectrum a (B x)) ∧
      ∀ y, b y ∈ range k → ¬ SpectralLeak a b B y := by
  obtain ⟨A,hA,ht⟩ := jech_tests_finite_initial hr hp hl hk
  choose B hB using fun x => ht.unsplit_superset hr hp hA.generates (b x)
  refine ⟨B,fun x => (hB x).1.2.1,fun x => (hB x).2,?_⟩
  rintro y ⟨t,e⟩ ⟨U,q,hu,hc,hq,he⟩
  apply ultra_generator hr hp (hA.generates _) hu hc
  apply U.subset_small he
  intro i hi hn
  apply hn
  have ho : OnSupport a (B (q i)) (k t) := e.symm ▸ (hq i).2
  exact (hB _).1.2.2 t ho (e.symm ▸ hi)

end InfinitaryCombinatorics.PCF
