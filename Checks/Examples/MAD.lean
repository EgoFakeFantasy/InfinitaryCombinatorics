import InfinitaryCombinatorics

/-! 几乎不交族的构造、理想、紧性与滤子。 -/

open Set Cardinal InfinitaryCombinatorics

section MadMathiasTests
open Forcing Forcing.MadMathias SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ChainCondition ℵ₁ (Completion (Poset A univ)) ∧
      InfiniteName (value A univ) ∧ (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ :=
  ⟨MadMathias.ccc _ _,destroys ha⟩

example {A : Set (Set ℕ)} {u : Set ℕ} (pos : ¬ InIdeal A u) :
    InfiniteName (value A u) ∧ (∀ n, n ∉ u → value A u n = ⊥) ∧
      ∀ s, meetValue (value A u) s = ⊤ ↔ ¬ InIdeal A (u ∩ s) :=
  ⟨infinite_iff.mpr pos,fun _ h => supported h,fun _ => meets_iff⟩

example {A B : Set (Set ℕ)} (hb : MAD B)
    (red : KatetovBlass (generatedIdeal A) (generatedIdeal B)) :
    ∃ f, FiniteToOne f ∧ InfiniteName (imageValue B univ f) ∧
      ∀ a ∈ A, finiteOn (imageValue B univ f) a = ⊤ :=
  (katetovBlass_iff A hb.1).mp red

example {A B : Set (Set ℕ)} (ha : MAD A) {f : ℕ → ℕ}
    (h : DiagonalImage A B univ f) :
    ∃ u : Set ℕ, ¬ InIdeal B u ∧ ∀ s, InIdeal A s → InIdeal B (u ∩ f ⁻¹' s) := by
  obtain ⟨u,_,pos,red⟩ := h.local_reduction ha
  exact ⟨u,pos,red⟩

end MadMathiasTests

section SSConsumers
open Forcing MeasureTheory

example {X : Type*} [Countable X] (J : SetIdeal X) (h : J.ShelahSteprans)
    (F : ℕ → Set (Set X)) (hf : ∀ n, J.FinPositive (F n)) :
    ∃ b, J.Small (· ∈ b) ∧ ∀ n, {s ∈ F n | s ⊆ b}.Infinite :=
  h.simultaneous F hf

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : AlmostStronglySeparable A) :
    MADTheory.Tight A := (almostStronglySeparable_implies_SS h).tight ha

example {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set (Set ℕ)} (h : SS A) {p : Completion (Forcing.Random.Poset μ)}
    (v : ℕ → ℕ → Completion (Forcing.Random.Poset μ)) (hp : p ≠ ⊥)
    (hv : ∀ i, ∀ b, InIdeal A b → p ≤ meetValue (v i) bᶜ) :
    ∃ b, InIdeal A b ∧ ∀ i, p ≤ meetValue (v i) b :=
  Forcing.Random.tight_of_ss h v hp hv

example {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set (Set ℕ)} (h : SS A) {p : Completion (Forcing.Random.Poset μ)}
    (v : ℕ → Completion (Forcing.Random.Poset μ)) (hv : p ≤ infiniteValue v)
    (ho : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ :=
  Forcing.Random.mad_below_of_ss h hv ho

example {I : Type} {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A)
    (v : ℕ → Completion (Cohen.Poset I)) (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ := Cohen.preserves_ss_mad ha h hv

end SSConsumers

section SSExtensionConsumers
open SetIdeal MADTheory Invariants Forcing MeasureTheory

example {A F : Set (Set ℕ)} (small : #A < pseudoIntersectionNumber)
    (h : FinPositive (generatedIdeal A) F) :
    ∃ Y ⊆ F, Y.Infinite ∧ (⋃₀ Y).Infinite ∧ (⋃₀ Y) ∈ Orthogonal A :=
  ss_escape small h

example {A : Set (Set ℕ)} (h : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ SS D ∧ Tight D := by
  obtain ⟨D,sub,mad,card,sep,ss,_⟩ := ss_extension h ha hc
  exact ⟨D,sub,card,sep,ss,ss.tight mad.1⟩

example {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set (Set ℕ)} (h : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ ∀ v : ℕ → Completion (Forcing.Random.Poset μ),
      InfiniteName v → (⨅ a : D, finiteOn v a.val) = ⊥ := by
  obtain ⟨D,sub,mad,_,_,ss,_⟩ := ss_extension h ha hc
  exact ⟨D,sub,mad,fun _ hv => Forcing.Random.preserves_mad ss hv⟩

end SSExtensionConsumers

section MadKatetovConsumers
open SetIdeal PcfProject.Ideal MADTheory

example {J : SetIdeal ℕ} (hj : J.IsProper) :
    (Katetov finiteSquare J ↔ KatetovBlass finiteSquare J) ∧
    (KatetovBlass finiteSquare J ↔ CopyBelow finiteSquare J) := finiteSquare_orders hj

example {A : Set (Set ℕ)} (ha : MAD A) :
    KatetovBlass (finiteSet ℕ) (generatedIdeal A) ∧
    ¬ Katetov (generatedIdeal A) (finiteSet ℕ) ∧
    KatetovBlass (generatedIdeal A) finiteSquare ∧
    ¬ Katetov finiteSquare (generatedIdeal A) :=
  ⟨(mad_sandwich ha).1.kb,(mad_sandwich ha).2.1,
    (mad_sandwich ha).2.2.1.kb,(mad_sandwich ha).2.2.2⟩

example {A : Set (Set ℕ)} (ha : ADFamily A) {s : Set ℕ} (hs : ¬ InIdeal A s) :
    ¬ Katetov finiteSquare ((generatedIdeal A).localize (· ∈ s)) :=
  (generated_weakP_local ha hs).not_finiteSquare

example {J : SetIdeal ℕ} (hj : J.Admissible) (ht : J.Tall) :
    ∃ A, MAD A ∧ ∀ s, InIdeal A s → J.Small (· ∈ s) := by
  obtain ⟨A,_,h,hk⟩ := small_mad_extension (A := ∅) hj ht ⟨by simp,by simp⟩ (by simp [SmallFamily])
  exact ⟨A,h,hk⟩

example {A B : Set (Set ℕ)} (ha : SS A) (hb : R0.AlmostDisjoint B)
    (hk : KatetovBlass (generatedIdeal A) (generatedIdeal B)) :
    Tight B := (ss_of_katetov ha hk.katetov).tight hb

end MadKatetovConsumers

section MadStrongKatetovConsumers
open SetIdeal MADTheory
variable {A B : Set (Set ℕ)} {s : Set ℕ}

example (ha : MAD A) (hb : MAD B) (hc : #A < #B) :
    ¬ Katetov (generatedIdeal A) (generatedIdeal B) :=
  fun h => hc.not_ge (mad_card_of_katetov ha hb.1.2 h)

example (ha : WeaklyTight A) (hb : MAD B)
    (h : Katetov (generatedIdeal A) (generatedIdeal B)) :
    WeaklyTight B ∧ StrongKatetov (generatedIdeal A) (generatedIdeal B) :=
  ⟨ha.of_katetov hb.1 h,(ha.strong_iff_katetov hb.1.2).mpr h⟩

example (ha : MAD A) (hs : s ∈ dual (generatedIdeal A)) :
    MAD (traceFamily A s) ∧ Katetov (generatedIdeal (traceFamily A s)) (generatedIdeal A) :=
  ⟨traceFamily_mad ha (dual_positive ha.1 hs),(traceFamily_dual ha.1 hs).2.katetov⟩

example (hb : MAD B) (hs : ¬ InIdeal B s)
    (h : Katetov (generatedIdeal A) (generatedIdeal B)) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧
      KatetovBlass (generatedIdeal A) (generatedIdeal (traceFamily B t)) :=
  kb_trace (fun i => inIdeal_of_finite A (finite_singleton i)) hb h hs

example (ha : WeaklyTight A) (hb : MAD B) (hs : ¬ InIdeal B s)
    (h : Katetov (generatedIdeal A) (generatedIdeal B)) :
    ∃ t ⊆ s, ¬ InIdeal B t ∧ ∃ u, ¬ InIdeal A u ∧ ∃ e : t ≃ ↥u,
      ∀ r : Set t, InIdeal (traceFamily B t) r ↔ InIdeal (traceFamily A u) (e '' r) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨t,ht,hp,hq,e,_,he⟩ := ha.equiv_trace hb hf hs
  exact ⟨t,ht,hp,_,hq,e,he⟩

end MadStrongKatetovConsumers

section KatetovMaximalConsumers
open MADTheory SetIdeal

example {A : Set (Set ℕ)} (h : KatetovMaximal A) {s : Set ℕ} (hs : ¬ InIdeal A s) :
    Katetov (generatedIdeal A) (generatedIdeal (traceFamily A s)) ∧
    Katetov (generatedIdeal (traceFamily A s)) (generatedIdeal A) :=
  h.uniform.equivalent hs

example {A B : Set (Set ℕ)} (ha : WeaklyTight A) (hb : MAD B)
    (hm : ∀ s, ¬ InIdeal A s → ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
      ∀ a ∈ A, InIdeal A (f ⁻¹' a)) (hk : Katetov (generatedIdeal A) (generatedIdeal B)) :
    ∃ g : ℕ → ℕ, ∀ s, InIdeal B s → InIdeal A (g ⁻¹' s) :=
  (ha.maximal_of_uniform (uniform_of_generator_maps ha.mad hm)).2 _ hb hk

example {A : Set (Set ℕ)} (ha : Tight A) : KatetovMaximal A ↔
    MAD A ∧ ∀ s, ¬ InIdeal A s → ∃ f : ℕ → ℕ, range f ⊆ s ∧
      ∀ u, InIdeal A u → InIdeal A (f ⁻¹' u) :=
  ha.maximal_iff_uniform.trans katetovUniform_iff

end KatetovMaximalConsumers

section OrbitConsumers
open MADTheory MADTheory.Orbit
variable {S : Set Shift} {A : Set (Set ℕ)}

example (hg : Good S A) {u v : Word} (hu : Over S u) (hru : Red u)
    (hv : Over S v) (hrv : Red v) (hne : u ≠ v) :
    {i | ∃ j, Walk u i j ∧ Walk v i j}.Finite :=
  free_iff.mp hg.free u v hu hru hv hrv hne

example (hc : Covers S A) (hg : Good S A) (ha : A.Infinite) : MAD (family S A) :=
  (hc.separable ⟨ha,hg.ad⟩ hg.family_ad).mad

example (hc : Covers S A) {s : Set ℕ} (hs : ¬ InIdeal (family S A) s) :
    ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
      ∀ a ∈ family S A, InIdeal (family S A) (f ⁻¹' a) :=
  hc.maps hs

example {f : Shift} (hf : f ∈ S) {s : Set ℕ} (ho : s ∈ Orthogonal (family S A)) :
    f ⁻¹' s ∈ Orthogonal (family S A) :=
  step_orthogonal (l := (f,false)) hf ho

end OrbitConsumers
section SparseOrbitConsumers
open MADTheory MADTheory.Orbit Invariants
variable {S : Set Shift} {A : Set (Set ℕ)}

example (hg : Good S A) (hs : #S < boundingNumber)
    {s : Set ℕ} (hi : s.Infinite) (ho : s ∈ Orthogonal (family S A)) :
    ∃ f : Shift, range f ⊆ s ∧ ADFamily (family (insert f S) A) ∧
      ∀ a ∈ family (insert f S) A, InIdeal (family (insert f S) A) (f ⁻¹' a) := by
  obtain ⟨f,h,hg'⟩ := hg.orthogonal_shift hs hi ho
  exact ⟨f,h,hg'.family_ad,fun _ k => generator_pullback (mem_insert _ _) k⟩

example (hg : Good S A) (hs : #S < boundingNumber)
    (ha : #A < boundingNumber) (X : ℕ → Set ℕ)
    (hx : ∀ i, ¬ InIdeal (family S A) (X i)) :
    ∃ b : Set ℕ, b ∈ family S (insert b A) ∧ b ⊆ (⋃ i, X i) ∧ ∀ i, (X i ∩ b).Infinite := by
  obtain ⟨b,h,hi,hg'⟩ := hg.positive_seed hs ha X hx
  exact ⟨b,subset_family S hg'.ad (mem_insert _ _),h,hi⟩

example (hg : Good S A) (hs : #S < boundingNumber) (ha : #A < boundingNumber)
    {s : Set ℕ} (hp : ¬ InIdeal (family S A) s) :
    ∃ f : Shift, range f ⊆ s ∧ Free (insert f S) := by
  obtain ⟨f,h,hg'⟩ := hg.positive_shift hs ha hp
  exact ⟨f,h,hg'.free⟩

end SparseOrbitConsumers
section OrbitRecursionConsumers
open MADTheory MADTheory.Orbit Invariants

example (h : boundingNumber = 𝔠) (A : Set (Set ℕ))
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ Tight D ∧
      ∀ s, ¬ InIdeal D s → ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
        ∀ a ∈ D, InIdeal D (f ⁻¹' a) := by
  obtain ⟨D,hD,hm,hsize,_,ht,hf,_⟩ := tight_orbit_extension h ha hc
  exact ⟨D,hD,hm,hsize,ht,hf⟩

example (h : boundingNumber = 𝔠) :
    ∃ D, CompletelySeparable D ∧
      ∀ X : ℕ → Set ℕ, (∀ n, ¬ InIdeal D (X n)) →
        ∃ b ∈ D, b ⊆ (⋃ n, X n) ∧ ∀ n, (X n ∩ b).Infinite := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,_,_,cs,_,_,hr⟩ := tight_orbit_extension h ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)
  exact ⟨D,cs,hr⟩

end OrbitRecursionConsumers
section GenericKatetovConsumers
open MADTheory SetIdeal Invariants

example (h : boundingNumber = 𝔠) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A)
    (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ Tight D ∧ MAD D ∧ ∀ B : Set (Set ℕ), MAD B →
      (∃ f : ℕ → ℕ, ∀ s, InIdeal D s → InIdeal B (f ⁻¹' s)) →
      ∃ g : ℕ → ℕ, ∀ s, InIdeal B s → InIdeal D (g ⁻¹' s) :=
  tight_katetov_generic h A ha hc

example (h : boundingNumber = 𝔠) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A)
    (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ Tight D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ KatetovMaximal D ∧
      ∀ s, ¬ InIdeal D s →
        Katetov (generatedIdeal (traceFamily D s)) (generatedIdeal D) := by
  obtain ⟨D,had,_,hd,hcs,ht,hu,hk,_⟩ := tight_katetov_extension h ha hc
  exact ⟨D,had,ht,hd,hcs,hk,hu.2⟩

end GenericKatetovConsumers
section TightObstructionConsumers
open MADTheory Invariants

example (h : boundingNumber < 𝔠) :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A < 𝔠 ∧
      ∀ D, A ⊆ D → ¬ Tight D := by
  obtain ⟨A,ha,hb,hn⟩ := tight_obstruction
  exact ⟨A,ha,hb.trans_lt h,hn⟩

example :
    (∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ Tight D ∧ KatetovMaximal D) ↔
    (∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ Tight D) :=
  tight_katetov_generic_iff.trans tight_generic_iff.symm

end TightObstructionConsumers

section CohenObstructionConsumers
open MADTheory Invariants Forcing

example {κ : Cardinal} (hc : κ ≤ 𝔠) :
    κ < boundingNumber ↔
      ∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A = κ →
        ∀ C : ℕ → Set ℕ, (∀ n, C n ∈ Orthogonal A) → (∀ n, (C n).Infinite) →
          Pairwise (fun i j => Disjoint (C i) (C j)) →
          ∃ s ∈ Orthogonal A, ∀ n, (C n ∩ s).Nonempty :=
  (orthogonal_rows_tfae hc).out 1 6

example (h : boundingNumber < 𝔠) :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A < 𝔠 ∧
      ∃ v : ℕ → Completion (Cohen.Poset ℕ), InfiniteName v ∧
        ∀ D, A ⊆ D → MAD D → (⨅ a : D, finiteOn v a.val) = ⊤ := by
  obtain ⟨A,ha,hb,v,hv,ho⟩ := cohen_obstruction
  exact ⟨A,ha,hb.trans_lt h,v,hv,fun D he hd =>
    top_unique (le_iInf fun a => (ho D he hd.1.2 a.val a.property).ge)⟩

example (h : boundingNumber = 𝔠) {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧
      ∀ (p : Completion (Cohen.Poset ℕ)) (v : ℕ → Completion (Cohen.Poset ℕ)),
        p ≤ infiniteValue v → (∀ a ∈ D, p ≤ finiteOn v a) → p = ⊥ := by
  obtain ⟨D,he,hd⟩ := cohen_indestructible_generic_iff.mpr h A ha hc
  exact ⟨D,he,cohen_indestructible_iff_local.mp hd⟩

end CohenObstructionConsumers

section WeakTightIdealTests
open SetIdeal MADTheory

example {A : Set (Set ℕ)} (h : MAD A) :
    WeaklyTight A ↔ ¬ Katetov (generatedIdeal A) wtIdeal :=
  weaklyTight_iff_not_wt h.1

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : ¬ WeaklyTight A) :
    CopyBelow (generatedIdeal A) wtIdeal ∧ ¬ Katetov finiteSquare wtIdeal :=
  ⟨copy_wt_of_not_weaklyTight ha h, wt_strict.2⟩

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : FiniteSquareLike (generatedIdeal A)) :
    WeaklyTight A ∧ MAD A :=
  ⟨h.weaklyTight ha,(h.weaklyTight ha).mad⟩

example : MeasurableSet (codes wtNat) ∧ ¬ Katetov finiteSquare wtNat :=
  ⟨wtNat_borel,fun hk => wt_strict.2 (hk.trans wtNat_equiv.1)⟩

end WeakTightIdealTests

section StrongTightTests
open SetIdeal MADTheory

example {I J : SetIdeal ℕ} (hj : Admissible J) (h : Raving I) (hk : Katetov I J) :
    ShelahSteprans J ∧ StronglyTight J ∧ ¬ Katetov J wtIdeal := by
  have r := h.of_katetov hk
  exact ⟨r.shelahSteprans hj,r.strong hj,r.not_wt hj⟩

example {I J : SetIdeal ℕ} (h : StronglyTight I) (hk : KatetovBlass I J)
    (hj : Admissible J) (X : ℕ → Set ℕ) (hx : ∀ n, Positive J (X n)) :
    ∃ b : Set ℕ, J.Small (· ∈ b) ∧ ∀ n, (X n ∩ b).Infinite :=
  ((h.of_kb hk).tight hj).infinite_hits hj hx

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : Raving (generatedIdeal A)) :
    Tight A ∧ MAD A := by
  have ht := tight_of_strong ha (h.strong (generated_admissible ha))
  exact ⟨ht,ht.weaklyTight.mad⟩

example {I : SetIdeal ℕ} (hi : Admissible I) (h : Raving I)
    (X : ℕ → Set (Set ℕ)) (hx : UniversalGamma I X) (hne : ∀ n, (X n).Nonempty) :
    ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ n, ∃ s ∈ X n, s ⊆ b := (raving_iff hi).mp h X hx hne

end StrongTightTests

section StrongKatetovTests
open SetIdeal MADTheory

example {A : Set (Set ℕ)} (ha : MAD A) (h : StronglyTight (generatedIdeal A))
    (B : ℕ → Set ℕ) (hi : ∀ n, (B n).Infinite)
    (f : ℕ → Set ℕ) (hf : ∀ n, f n ∈ A) (sub : ∀ n, B n ⊆ f n)
    (fin : ∀ a, (f ⁻¹' {a}).Finite) :
    ∃ b, InIdeal A b ∧ ∀ n, (B n ∩ b).Nonempty :=
  (strongly_tight_iff ha).mp h B hi f hf sub ((finiteToOne_iff f).mpr fin)

example {A B : Set (Set ℕ)} (ha : MAD A) (hb : R0.AlmostDisjoint B)
    (h : StronglyTight (generatedIdeal A)) (hk : Katetov (generatedIdeal A) (generatedIdeal B)) :
    StronglyTight (generatedIdeal B) ∧ MAD B := by
  have perm := strongly_tight_of_katetov (generated_admissible ha.1) h hb.2 hk
  exact ⟨perm,(tight_of_strong hb perm).weaklyTight.mad⟩

example {A B : Set (Set ℕ)} (ha : MAD A) (hb : MAD B)
    (h : StronglyTight (generatedIdeal A)) (hk : Katetov (generatedIdeal A) (generatedIdeal B)) :
    ¬ Katetov (generatedIdeal B) wtIdeal :=
  (((strongly_tight_mad_transfer ha hb h hk).tight
    (generated_admissible hb.1)).weak (generated_admissible hb.1)).not_wt

end StrongKatetovTests

section StrongBoundTests
open SetIdeal MADTheory Invariants

example {A : Set (Set ℕ)} (ha : MAD A) (low : #A < dominatingNumber) :
    ¬ StronglyTight (generatedIdeal A) :=
  fun h => low.not_ge (dominating_le_strong ha.1 h)

example {A : Set (Set ℕ)} (ha : ADFamily A) (small : #A < pseudoIntersectionNumber)
    (X : ℕ → Set ℕ) (hx : StrongTest (generatedIdeal A) X) :
    ∃ b ∈ Orthogonal A, ∀ n, (X n ∩ b).Nonempty :=
  strong_escape_p ha small hx

example {A : Set (Set ℕ)} (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A)
    (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ Tight D ∧ StrongMembers D := by
  obtain ⟨D,sub,mad,card,sep,ht,hs⟩ := strong_extension h ha hc
  exact ⟨D,sub,card,sep,tight_of_strong mad.1 ht,hs⟩

example {A : Set (Set ℕ)} (h : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ StronglyTight (generatedIdeal D) :=
  strong_extension_p h ha hc

end StrongBoundTests

section JointExtensionConsumers
open SetIdeal MADTheory Invariants Forcing MeasureTheory

example {A : Set (Set ℕ)} (pc : pseudoIntersectionNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      StronglyTight (generatedIdeal D) ∧ SS D ∧ Tight D ∧
      (∀ {I : Type} (v : ℕ → Completion (Cohen.Poset I)), InfiniteName v →
        (⨅ a : D, finiteOn v a.val) = ⊥) ∧
      (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (v : ℕ → Completion (Forcing.Random.Poset μ)), InfiniteName v →
          (⨅ a : D, finiteOn v a.val) = ⊥) := by
  obtain ⟨D,sub,mad,card,sep,st,ss,_,_⟩ := simultaneousSSStrong pc ha hc
  refine ⟨D,sub,mad,card,sep,st,ss,ss.tight mad.1,?_,?_⟩
  · intro I v hv
    exact Cohen.preserves_ss_mad mad.1 ss hv
  intro X _ μ _ v hv
  exact Forcing.Random.preserves_mad ss hv

end JointExtensionConsumers

section MadHurewiczTests
open SetIdeal MADTheory

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A) :
    MAD A ∧ HurewiczCodes (generatedIdeal A) ∧ MengerCodes (generatedIdeal A) :=
  ⟨h.mad ha, h.hurewiczCodes ha,
    (mengerCodes_iff (J := generatedIdeal A) (ideal_proper_of_infinite_ad ha)).mpr
      (h.finHurewicz ha.2).canjar⟩

example {A : Set (Set ℕ)} (ha : ADFamily A) (h : SS A) (X : ℕ → Set (Set ℕ))
    (hx : ∀ n, FinPositive (generatedIdeal A) (X n)) :
    ∃ t : ℕ → ℕ → Set ℕ, (∀ i n, t i n ∈ X n) ∧
      ∀ b, InIdeal A b → ∃ i k, ∀ n ≥ k, Disjoint (t i n) b :=
  ss_columns h ha hx

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A)
    (U : ℕ → Set (Set (ℕ → Bool)))
    (hu : ∀ n, (∀ W ∈ U n, IsOpen W) ∧ (generatedIdeal A).codes ⊆ ⋃₀ (U n)) :
    ∃ V : ℕ → Set (Set (ℕ → Bool)), (∀ n, (V n).Finite ∧ V n ⊆ U n) ∧
      ∀ x ∈ (generatedIdeal A).codes, ∃ k, ∀ n ≥ k, x ∈ ⋃₀ (V n) :=
  hurewiczCodes_iff_eventually.mp (h.hurewiczCodes ha) U hu

end MadHurewiczTests

section MathiasPreservationTests
open Forcing Forcing.MadMathias SetIdeal Invariants

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) :
    (PreservesUnbounded A ↔ HurewiczCodes (generatedIdeal A)) ∧
    (AlmostBounding A ↔ PreservesUnbounded A) := by
  have p := ideal_proper_of_infinite_ad ha
  exact ⟨preserves_iff p, (almost_bounding_iff p).trans (preserves_iff p).symm⟩

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A)
    {F : Set (ℕ → ℕ)} (hu : Invariants.Relational.Unbounded EventuallyLE F)
    {v : ℕ → ℕ → Completion (Poset A univ)} (hv : PartitionName v) :
    (∃ x ∈ F, leStar (checkName _ x) v = ⊥) ∧
      InfiniteName (value A univ) ∧ (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ := by
  obtain ⟨_,_,pres,des⟩ := ss_preserves_and_destroys ha h
  exact ⟨escape (ideal_proper_of_infinite_ad ha) pres hu hv, des⟩

example {A : Set (Set ℕ)} {X : ℕ → Set (Set ℕ)}
    (hx : ∀ i, FinPositive (generatedIdeal A) (X i)) :
    ∃ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v ∧
      ∀ b, InIdeal A b → leStar (checkName _ (firstEndpoint X b)) v = ⊤ :=
  ⟨blockName A X, block_partition hx, fun _ hb => block_dominates hx hb⟩

end MathiasPreservationTests

section MathiasFilterTests
open Forcing Forcing.MadMathias SetIdeal

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : ¬ MengerCodes (generatedIdeal A)) :
    ∃ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v ∧
      ∀ x, leStar (checkName _ x) v = ⊤ :=
  adds_dominating (mt (mengerCodes_iff
    (J := generatedIdeal A) (ideal_proper_of_infinite_ad ha)).mpr h)

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A) :
    NoDominating A ∧ InfiniteName (value A univ) ∧
      (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ :=
  ⟨no_dominating (ideal_proper_of_infinite_ad ha) (h.finHurewicz ha.2).canjar,
    destroys (h.mad ha)⟩

example (F : Filter ℕ) [F.NeBot] (free : F ≤ Filter.cofinite) :
    (∀ s : Set ℕ, InIdeal (generators F) (univ \ s) ↔ s ∈ F) ∧
    (NoDominating (generators F) ↔ Covers (filterCodes F) {Set.univ}) ∧
    (AlmostBounding (generators F) ↔ Covers (filterCodes F) {D | D.Infinite}) ∧
    (PreservesUnbounded (generators F) ↔ Covers (filterCodes F) {D | D.Infinite}) :=
  ⟨reservoir_iff free, canjar_filter_iff free, almost_bounding_filter_iff free,
    preserves_filter_iff free⟩

end MathiasFilterTests

section MathiasSplittingTests
open Forcing Forcing.MadMathias SetIdeal Invariants

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A)
    (v : ℕ → ℕ → Completion (Poset A univ)) (hv : ∀ n, InfiniteName (v n)) :
    ∃ s, ∀ n, splits (v n) (checkSubset _ s) = ⊤ := by
  obtain ⟨s,hs⟩ := ground_split (ideal_proper_of_infinite_ad ha)
    (h.finHurewicz ha.2) (by simpa using aleph0_lt_boundingNumber) v
  exact ⟨s,fun n => top_unique ((infiniteValue_iff.mpr (hv n)).ge.trans (hs n))⟩

example {A : Set (Set ℕ)} (proper : ¬ InIdeal A univ)
    (hp : PreservesUnbounded A) :
    NoUnsplit A ∧ NoDominating A :=
  ⟨no_unsplit proper hp.selection,no_dominating proper hp.selection.canjar⟩

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A) :
    NoUnsplit A ∧ InfiniteName (value A univ) ∧
      (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ := by
  obtain ⟨_,_,u,_,_,_,z⟩ := shelah_steprans_mathias ha h
  exact ⟨u,z⟩

end MathiasSplittingTests

section RavingPackingConsumers
open SetIdeal MADTheory Invariants

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hc : A.Countable)
    {X : ℕ → Set (Set ℕ)} (h : UniversalGamma (generatedIdeal A) X)
    (hne : ∀ n, (X n).Nonempty) :
    ∃ b, ADFamily (insert b A) ∧ ∃ c, InIdeal (insert b A) c ∧
      ∀ n, ∃ s ∈ X n, s ⊆ c := by
  obtain ⟨b,_,ho,hit⟩ := gamma_pack hc ha.1.nonempty h
  obtain ⟨a,ha'⟩ := ha.1.nonempty
  have small : ∃ d, ADFamily (insert d A) ∧ InIdeal (insert d A) b := by
    rcases b.finite_or_infinite with f | i
    · exact ⟨a,by rw [insert_eq_of_mem ha']; exact ha.2,inIdeal_of_finite _ f⟩
    exact ⟨b,ad_insert_orthogonal ha.2 i ho,inIdeal_of_mem (mem_insert _ _)⟩
  obtain ⟨d,ad,hb⟩ := small
  choose t ht using hne
  refine ⟨d,ad,_,hb.union (inIdeal_of_finite _ (hit.biUnion
    (t := t) (fun i _ => h.1 i _ (ht i)))),fun n => ?_⟩
  by_cases good : ∃ s ∈ X n, s ⊆ b
  · obtain ⟨s,mem,sub⟩ := good
    exact ⟨s,mem,sub.trans subset_union_left⟩
  exact ⟨_,ht n,fun _ hs => Or.inr (mem_iUnion₂.mpr ⟨n,good,hs⟩)⟩

example {A : Set (Set ℕ)} (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ SS D ∧
      StronglyTight (generatedIdeal D) ∧ ¬ Katetov (generatedIdeal D) wtIdeal := by
  obtain ⟨D,sub,mad,card,sep,r,_⟩ := raving_extension_ch ch ha hc
  have adm := generated_admissible mad.1
  exact ⟨D,sub,card,sep,r.shelahSteprans adm,r.strong adm,r.not_wt adm⟩

end RavingPackingConsumers

section PMadConsumers
open Forcing PMad

example (p : PMad.Poset) (b : Set ℕ) (h : InIdeal p.fam b) :
    cone p ≤ smallName (checkSubset PMad.Algebra b) :=
  (small_le h).trans_eq (check_small b).symm

example (v : ℕ → PMad.Algebra) (h : InfiniteName v) :
    (⨆ a, PMad.member a ⊓ meetValue v a) = ⊤ :=
  top_unique ((infiniteValue_iff.mpr h).ge.trans (PMad.maximal v))

example (X : PMad.Table) (p : PMad.Algebra) (h : p ≤ gammaValue X) :
    p ≤ packedValue X := h.trans (PMad.raving X)

example (X : PMad.Table) (h : gammaValue X = ⊤) :
    GenericMAD ∧ packedValue X = ⊤ :=
  ⟨generic_raving_mad.1, top_unique (h.ge.trans (generic_raving_mad.2 X))⟩

end PMadConsumers

section OmegaStarConsumers
open TBE TBE.PsiSpace Topology

example {X : Type*} [TopologicalSpace X] [T1Space X] (p : FreeUltra) :
    PPseudocompact p (Exp X) ↔ PPseudocompact p X := Exp.pPseudo_iff

example (D : Set ℕ → Set (Set ℕ)) (hD : ∀ i, ModFinDense (D i)) :
    ∃ (M : Set (Set ℕ)) (C : FinSequence ℕ), MAD M ∧ #M = 𝔠 ∧
      ∀ (p : FreeUltra) (K : Exp (PsiSpace M)),
        Filter.Tendsto (blocks M C) (p.val : Filter ℕ) (𝓝 K) →
          ∀ i, ∃ B ∈ D i, B ∈ p.val :=
  encode_dense D hD

example :
    (∀ M : Set (Set ℕ), MAD M → Pseudocompact (Exp (PsiSpace M))) ↔
      ∀ D : Set ℕ → Set (Set ℕ), (∀ i, ModFinDense (D i)) →
        ∃ G, ModFinFilter G ∧ ∀ i, ∃ B ∈ D i, B ∈ G :=
  all_hyperspaces_iff.trans continuum_FA_iff.symm

example (h : novakOmegaStar ≤ 𝔠) :
    ∃ M : Set (Set ℕ), MAD M ∧ #M = 𝔠 ∧ ¬ Pseudocompact (Exp (PsiSpace M)) := by
  by_contra! hn
  exact h.not_gt (large_hyperspaces_iff.mp hn)

end OmegaStarConsumers

section VietorisConsumers
open TBE TBE.PsiSpace Filter Topology

example {A : Set (Set ℕ)} (hA : ADFamily A) :
    (∀ f : Exp (PsiSpace A) → ℝ, Continuous f → ∃ b : ℝ, ∀ x, |f x| ≤ b) ↔
    ∀ C : FinSequence ℕ, ∃ K, MapClusterPt K atTop (blocks A C) := hyperspace_iff hA.1

example {A : Set (Set ℕ)} {C : FinSequence ℕ} {L : Set A} (hL : L.Nonempty) :
    MapClusterPt (branches L hL) atTop (blocks A C) ↔
      ∀ P : Set ℕ, (∀ a ∈ L, (a.val \ P).Finite) →
        R0.Centered (insert {n | C.block n ⊆ P} ((fun a : A => R0.trace C a.val) '' L)) :=
  cluster_branches_iff hL

example {A : Set (Set ℕ)} {C : FinSequence ℕ} {p : Ultrafilter ℕ}
    (hp : (p : Filter ℕ) ≤ atTop)
    (h : ∀ f : ℕ → ℕ, (∀ n, f n ∈ C.block n) → ∃ a ∈ A, {n | f n ∈ a} ∈ p) :
    ∃ K, Tendsto (blocks A C) (p : Filter ℕ) (𝓝 K) := tendsto_of_captures hp h

end VietorisConsumers

section WideAntichainConsumers
open BaseTree Invariants TBE TBE.PsiSpace

example (X : Set ℕ) (hx : X.Infinite) :
    ∃ A, MADTheory.MaximalOn A univ ∧ #{b ∈ A | (X ∩ b).Infinite} = 𝔠 := by
  obtain ⟨B,hb,h⟩ := wide_rows
  obtain ⟨j,hj⟩ := h X hx
  exact ⟨B j,hb j,hj⟩

example (h : 𝔠 < novakOmegaStar) : distributivityNumber = 𝔠 :=
  fa_height (continuum_FA_iff.mpr h)

example (h : distributivityNumber < 𝔠) :
    ∃ M : Set (Set ℕ), MAD M ∧ #M = 𝔠 ∧ ¬ Pseudocompact (Exp (PsiSpace M)) :=
  bad_hyperspace_of_gap h

end WideAntichainConsumers

section BaseTreeConsumers
open BaseTree Invariants TBE TBE.PsiSpace

example (D : Rows) (hd : ∀ i, ModFinDense (D i)) :
    ∃ T : Rows, IsBase T ∧ ∀ i, ∀ x ∈ T i, ∃ b ∈ D i, AlmostSubset x b := by
  obtain ⟨T,ht,h⟩ := exists_refining D hd
  exact ⟨T,ht,fun i _ hx => (h i hx).2⟩

example {T : Rows} (ht : IsBase T) {i j : Height} {y : Set ℕ} (hij : i < j) (hy : y ∈ T j) :
    ∃! x, x ∈ T i ∧ AlmostSubset y x :=
  ht.predecessor hij hy

example :
    (∀ M : Set (Set ℕ), MAD M → Pseudocompact (Exp (PsiSpace M))) ↔
    distributivityNumber = 𝔠 ∧ ∀ T : Rows, IsBase T → ∃ C, IsBranch T C ∧ #C = 𝔠 :=
  all_hyperspaces_iff_cardinal

example {T : Rows} (ht : IsBase T) (h : ¬ ∃ C, IsBranch T C ∧ Cofinal T C) :
    ∃ M : Set (Set ℕ), MAD M ∧ #M = 𝔠 ∧ ¬ Pseudocompact (Exp (PsiSpace M)) := by
  by_contra! hn
  exact h ((fa_iff_cofinal.mp (continuum_FA_iff.mpr (large_hyperspaces_iff.mp hn))).2 T ht)

end BaseTreeConsumers

section FinIntersectionConsumers
open MADTheory Invariants

example : pseudoIntersectionNumber ≤ almostDisjointSeparationNumber ∧
    almostDisjointSeparationNumber ≤ boundingNumber := separation_bounds

example {A : Set (Set ℕ)} (hm : MAD A) (h : R0.FinIntersecting A) :
    ∀ f : Exp (TBE.PsiSpace A) → ℝ, Continuous f → ∃ b : ℝ, ∀ K, |f K| ≤ b :=
  TBE.PsiSpace.hyperspace_of_finIntersecting hm h

example (h : almostDisjointnessNumber < R0.splittingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = almostDisjointnessNumber ∧
      R0.FinIntersecting A ∧ Pseudocompact (Exp (TBE.PsiSpace A)) :=
  TBE.PsiSpace.hyperspace_of_a_lt_s h

example {A : Set (Set ℕ)} (hap : almostDisjointSeparationNumber = 𝔠)
    (hs : R0.splittingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ R0.FinIntersecting D ∧
      Pseudocompact (Exp (TBE.PsiSpace D)) :=
  finIntersecting_hyperspace_extension hap hs ha hc

end FinIntersectionConsumers

section GreedyTraceConsumers
open MADTheory Invariants

example (h : almostDisjointSeparationNumber = 𝔠) :
    ∃ D : Set (Set ℕ), MAD D ∧ #D = 𝔠 ∧
      ∀ f : Exp (TBE.PsiSpace D) → ℝ, Continuous f → ∃ b : ℝ, ∀ K, |f K| ≤ b :=
  pseudocompact_of_ap_eq_c h

example {A : Set (Set ℕ)} (h : almostDisjointSeparationNumber = 𝔠)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ Pseudocompact (Exp (TBE.PsiSpace D)) :=
  pseudocompact_extension_of_ap_eq_c h ha hc

end GreedyTraceConsumers
