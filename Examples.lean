import InfinitaryCombinatorics
import Lean

/-! Consumer checks: these statements deliberately spell out the intended public semantics. -/
open Set Cardinal InfinitaryCombinatorics

example {X : Type*} (A : Set (Set X)) : MAD A ↔
    R0.AlmostDisjoint A ∧ ∀ B,
      ((∀ a ∈ B, a.Infinite) ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).Finite) →
      A ⊆ B → B = A := mad_iff_maximal A

example {X : Type*} (A : Set (Set X)) (hA : R0.AlmostDisjoint A) :
    ¬ InIdeal A Set.univ := ideal_proper_of_infinite_ad hA

example : ADFamily ({Set.univ} : Set (Set ℕ)) := by
  constructor
  · intro a ha
    have : a = Set.univ := mem_singleton_iff.mp ha
    simpa [this] using (infinite_univ : (Set.univ : Set ℕ).Infinite)
  · intro a ha b hb hab
    exact (hab ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)).elim

example : ¬ R0.AlmostDisjoint ({Set.univ} : Set (Set ℕ)) :=
  fun h => h.1 (finite_singleton Set.univ)

example (c : PairColoring ℕ ℕ) (hc : c.TriangleFree) :
    (∀ d : ℕ → ℕ, ∃ x y, x ≠ y ∧ c.color x y = d x ∧ d x = d y) ↔
    ∀ d, ¬ (c.extend d 0).TriangleFree := c.blocksExtensions_iff hc 0

example : ¬ (PairColoring.mk (fun _ _ : ℕ => ()) (fun _ _ => rfl)).TriangleFree := by
  intro h
  exact h 0 1 2 (by decide) (by decide) (by decide) () ⟨rfl, rfl, rfl⟩

example {V K : Type*} {c : PairColoring V K} {s : Set V} {k : K}
    (hs : s.Infinite) (hc : c.Monochromatic s k) : c.HasClique 4 :=
  monochromatic_hasClique hs hc 4

example {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (x y : ι → Bool) (hxy : x ≠ y) :
    x (delta x y hxy) ≠ y (delta x y hxy) ∧
      ∀ γ < delta x y hxy, x γ = y γ := delta_spec x y hxy

example (n : ℕ) : (DisjointType.separated (n + 1)).depth = 0 :=
  DisjointType.separated_depth n

example : ∃ (width : ℕ → ℕ) (t : ∀ k, DisjointType (width k + 1)),
    BoundedTypeDepth width t ∧ ¬ BoundedTypeWidth width :=
  exists_boundedDepth_unboundedWidth

example : Directed.Acyclic (⟨fun _ _ : ℕ => False⟩ : Digraph ℕ) := by
  rintro n ⟨p⟩
  exact p.edge ⟨0, p.positive⟩

example {V K : Type*} (D : Digraph V) (c : V → K) :
    Directed.IsDicoloring D c ↔
      ∀ k, Directed.Acyclic (Directed.pullback D (fun x : {v // c v = k} => x.val)) :=
  Directed.isDicoloring_iff_fibers D c

example {X : Type*} {A B : Set (Set X)} (hA : ¬ R0.FinIntersecting A)
    (hAB : A ⊆ B) (hB : MAD B) : MAD B ∧ ¬ R0.FinIntersecting B :=
  nonFI_mad_extension hA hAB hB

#check Pr1Witness
#check TypeGuessing
#check DeltaRegressive
#check HasChromaticNumber
#check Directed.HasDichromaticNumber

example (S : Set (Set ℕ)) (hS : S.Countable) :
    ∃ i : Set ℕ, i.Infinite ∧ ∀ s ∈ S, ¬ ((i ∩ s).Infinite ∧ (i \ s).Infinite) :=
  exists_unsplit_of_countable S hS

example {X : Type*} (A : Set (Set X)) (hA : A.Countable) : R0.FinIntersecting A :=
  finIntersecting_of_countable A hA

example : ℵ₁ ≤ R0.splittingNumber ∧ R0.splittingNumber ≤ 2 ^ ℵ₀ :=
  ⟨aleph_one_le_splittingNumber, splittingNumber_le_continuum⟩

/- Test the actual transitive imports of a base-only consumer. -/
open Lean Elab Command in
run_elab do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`Formalizations).isPrefixOf m || (`YesMetaZFC).isPrefixOf m ||
        m == `R0 || m == `R0.Main || m == `R0.TreeConstruction then
      throwError "Paper import in public library: {m}"
  logInfo "Base import isolation passed"

section
universe u
variable {X : Type u} {J : SetIdeal X}

example (F : Filter X) : SetIdeal.dual (SetIdeal.ofFilter F) = F :=
  SetIdeal.dual_ofFilter F

example (h : SetIdeal.Admissible J) : SetIdeal.additivity J ≤ SetIdeal.cofinality J :=
  (SetIdeal.add_le_non h).trans (SetIdeal.non_le_cof h.1)

example (s : Set X) (h : SetIdeal.Positive J s) :
    ∃ U : SetIdeal X, U.IsUltrafilterDual ∧ PcfProject.Ideal.Le J U ∧ s ∈ SetIdeal.dual U :=
  (SetIdeal.positive_iff_ultra J s).mp h

example {A : Set (Set X)} (h : R0.AlmostDisjoint A) :
    MAD A ↔ ∀ s : Set X, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ InIdeal A t :=
  MADTheory.mad_iff_tall h

example {A : Set (Set X)} (h : MADTheory.Tight A) : MAD A :=
  h.weaklyTight.mad

example [Infinite X] : PairPartition X Bool ℵ₀ := pairPartition_aleph0 X Bool
example {s : Set X} [LinearOrder X] [NoMaxOrder X] (h : DiamondOn s) (x : X) :
    2 ^ #(Iic x) ≤ #X := h.power_bound x

-- These assignments check the universe without raising the index or the values.
example : Type u := SetIdeal X
example (a : X → Cardinal.{u}) : Type u := PCF.Section a
example (a : X → Cardinal.{u}) : Type u := PCF.ClosedSection a
example (a : X → Cardinal.{u}) (f : PCF.ClosedSection a) (i : X) : Type u := PCF.Cut f i
example : Type u := PCF.Hull.HullCode X
example : Type u := X → PCF.Hull.HullCode X
example (a : X → Cardinal.{u}) (κ : Cardinal.{u}) : Type u :=
  PCF.LocalizedScaleSupport a (PCF.belowIdeal a κ) κ
example (κ : Cardinal.{u}) (hκ : κ.IsRegular) (U : SetIdeal X) (hu : U.IsUltrafilterDual) :
    ∃ θ : Cardinal.{u}, θ.IsRegular ∧
      PcfProject.HasTrueCofinality (PCF.frame (fun _ : X => κ) U) (PCF.length θ) :=
  PCF.ultra_tcf_indexed (fun _ => hκ) hu
example (κ : Cardinal.{u}) : Type u := PCF.Point κ
example (a : X → Cardinal.{u}) (J : SetIdeal X) : Type u := PcfProject.ProductElement (PCF.frame a J)
example [Finite X] (a : X → Cardinal.{u}) (h : ∀ x, (a x).IsRegular) (κ : Cardinal.{u}) :
    PCF.Possible a κ ↔ ∃ x, a x = κ := PCF.finite_possible_iff a h κ

example (κ : Cardinal.{0}) (hk : κ.IsRegular) : ¬ PCF.Possible (fun _ : Empty => κ) κ := by
  rw [PCF.finite_possible_iff _ (fun _ => hk)]
  rintro ⟨i,_⟩
  exact nomatch i
end

example : ℵ₁ ≤ Invariants.pseudoIntersectionNumber ∧ Invariants.pseudoIntersectionNumber ≤
    R0.splittingNumber := Invariants.pseudo_bounds
example : ℵ₁ ≤ Invariants.boundingNumber ∧ Invariants.boundingNumber ≤
    MADTheory.almostDisjointnessNumber ∧ MADTheory.almostDisjointnessNumber ≤ 𝔠 :=
  Invariants.almostDisjointness_bounds

-- The repeated-label example cannot use an injective enumeration.
example (κ : Cardinal.{0}) (hr : κ.IsRegular) (hp : 2 ^ #ℕ < κ) :
    ∃ S : Set ℕ, PCF.Jump (fun _ : ℕ => κ) S κ :=
  (PCF.possible_iff_jump (fun _ => hr) (fun _ => hp)).mp
    (PCF.possible_coordinate _ (fun _ => hr) 0)

section NewConsumers
universe w
variable {I : Type w} [Infinite I] {a : I → Cardinal.{w}}

example (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, 2 ^ #I < a i)
    {θ : Cardinal.{w}} (ht : PCF.Possible a θ) :
    ∃ b : Set I, PCF.Generates a θ b ∧ ¬ (PCF.belowIdeal a θ).Small b ∧
      PcfProject.HasTrueCofinality (PCF.frame a ((PCF.belowIdeal a θ).localize b))
        (PCF.length θ) := PCF.generator_scale ha hr hp ht

example (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular) (hmin : ∀ i, #I < a i)
    (hc : ∀ i (ρ : Cardinal.{w}), ρ.IsRegular → 2 ^ #I < ρ → ρ ≤ a i → ρ ∈ range a)
    {θ μ : Cardinal.{w}} (ht : θ.IsRegular) (hp : 2 ^ #I < θ) (hle : θ ≤ μ)
    (hm : PCF.Possible a μ) : PCF.Possible a θ :=
  PCF.no_holes_above_power ha hr hmin hc ht hp hle hm

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ Y, ¬ InIdeal A Y ∧ ∃ L : Set ℕ → ℕ, ∀ n : ℕ, ∀ S ⊆ Y, ¬ InIdeal A S →
      {a ∈ A | L a = n ∧ (a ∩ S).Infinite}.Infinite := MADTheory.slicing ha

example [LinearOrder I] [WellFoundedLT I] [SuccOrder I] [NoMaxOrder I]
    (h : #I = ℵ₁) (T : TBE.BinarySouslinTree I) :
    T.tree.Suslin ∧ ¬ MartinFor I (I × T.nodes) :=
  ⟨T.suslin h, T.not_martin h⟩
end NewConsumers

section SquareConsumers
open Invariants Invariants.Cichon SetIdeal
universe v
variable {κ : Cardinal.{v}}

example : WeakSquare (ℵ₀ : Cardinal.{v}) := jensenSquare_aleph0.weak le_rfl

example (hk : ℵ₀ ≤ κ) (h : JensenSquare κ) :
    ¬ TreeProperty (Order.succ κ).ord.ToType := fun tp => tp.not_weakSquare hk (h.weak hk)

example {J : Type v} [LinearOrder J] {a : J → Cardinal.{v}} (ha : PCF.Factors a κ)
    (F : PCF.TailScale a (PCF.Point (Order.succ κ))) (hk : ℵ₀ ≤ κ) (hw : WeakSquare κ) :
    ¬ Stationary {δ | PCF.BadAt F.seq δ} :=
  fun hs => (PCF.bad_iff_stationary _).mpr hs (F.good_of_weakSquare ha hk hw)

example : additivity category = min boundingNumber (covering category) := add_category_eq
example : cofinality category = max dominatingNumber (uniformity category) := cof_category_eq
example : additivity nullIdeal ≤ additivity category ∧ cofinality category ≤ cofinality nullIdeal :=
  ⟨add_null_le_add_category,cof_category_le_cof_null⟩
example (s : Set (ℕ → Bool)) : category.Small s ↔ IsMeagre s := Iff.rfl
example (s : Set (ℕ → Bool)) : nullIdeal.Small s ↔ law s = 0 := Iff.rfl
example {X I : Type v} [LinearOrder X] [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    [LinearOrder I] {a : I → Cardinal.{v}} {θ : Cardinal.{v}} (F : PCF.TailScale a X)
    (ha : PCF.Factors a κ) (hx : κ ≤ #X) (hr : θ.IsRegular) (hi : #I < θ)
    (hcf : θ < Order.cof X) (h : PCF.OrderedTransfer X I κ θ) :
    Stationary {δ : X | Order.cof (Iio δ) = θ ∧ ¬ PCF.GoodAt F.seq δ} := by
  intro D hd
  obtain ⟨δ,⟨hc,_,hn⟩,hm⟩ :=
    F.stationary_bad_of_transfer (fun i => (ha.below i).le) hx hr hi hcf h D hd
  exact ⟨δ,⟨hc,hn⟩,hm⟩
example {I : Type v} [LinearOrder I] {a : I → Cardinal.{v}} (ha : PCF.Factors a κ)
    (hi : #I < κ) (hk : ℵ₀ ≤ κ) (hg : 2 ^ κ = Order.succ κ) (hs : JensenSquare κ) :
    ∃ F : PCF.TailScale a (PCF.Point (Order.succ κ)), PCF.VeryGoodScale F.seq ∧
      ¬ Stationary {δ | PCF.BadAt F.seq δ} := by
  obtain ⟨F,hF⟩ := ha.veryGood_of_gch_square hi hk hg hs
  exact ⟨F,hF,fun ht => (PCF.bad_iff_stationary _).mpr ht hF.good⟩

example {I : Type v} [LinearOrder I] {a : I → Cardinal.{v}} {θ : Cardinal.{v}}
    (ha : PCF.Factors a κ) (hi : #I < κ) (hk : ℵ₀ ≤ κ)
    (hg : 2 ^ κ = Order.succ κ) (hr : θ.IsRegular) (hI : #I < θ) (ht : θ ≤ κ)
    (h : PCF.OrderedTransfer (PCF.Point (Order.succ κ)) I κ θ) : ¬ WeakSquare κ := by
  obtain ⟨F,hf,_⟩ := ha.bad_of_gch_transfer hi hk hg hr hI ht h
  exact F.bad_not_weakSquare ha hk hf
end SquareConsumers

section ProgressiveConsumers
open PCF
universe p
variable {I : Type p} {a : I → Cardinal.{p}} {κ θ : Cardinal.{p}}

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (ht : Possible a θ) :
    ∃ S : Set I, ∀ T : Set I, (belowIdeal a (Order.succ θ)).Small T ↔
      (belowIdeal a θ).Small (T \ S : Set I) :=
  progressive_generator hr hp ht

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B : I → Set I, (∀ j, Generates a (a j) (B j)) ∧
      ∀ i j, i ∈ B j → B i ⊆ B j :=
  transitive_generators hr hp

example [Nonempty I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (S : Set I) :
    ∃ (k : Set I → Cardinal.{p}) (B : Set I → Set I) (F : Finset (Set I)),
      (∀ x, Generates a (k x) (B x) ∧ pcfClosure a (B x) = B x) ∧
      (∀ x ∈ F, OnSupport a S (k x)) ∧ S ⊆ ⋃ x ∈ F, B x := by
  obtain ⟨k,B,hk,hB⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hc⟩ := finite_cover hr hp (fun μ => (hk μ).mp) (fun x => (hB x).1) S
  exact ⟨k,B,F,fun x => ⟨(hB x).1,(hB x).2.1⟩,hF,hc⟩

-- The first successor has no strict powerset gap, by Cantor.
example {κ : Cardinal.{0}} (h : κ = Order.succ #ℕ) :
    Order.cof (Section (fun _ : ℕ => κ)) = κ := by
  subst κ
  have hr := isRegular_succ (aleph0_le_mk ℕ)
  have hp := Order.lt_succ #ℕ
  exact pointwise_cof (fun _ => hr) (fun _ => hp)
    (possible_coordinate _ (fun _ => hr) 0) (fun μ hμ =>
      ((constant_possible_iff hr hp μ).mp hμ).le)

example (hk : κ.IsSingular) (hl : κ.IsStrongLimit) :
    Order.succ κ ≤ pseudopower κ ∧ pseudopower κ ≤ 2 ^ κ := by
  rw [← singular_strong_limit_power hk hl]
  exact ppAt_bounds hk le_rfl
end ProgressiveConsumers

section CoveringConsumers
open PCF
universe r
variable {I X : Type r} {a : I → Cardinal.{r}} {μ σ θ κ L : Cardinal.{r}}

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {J : PcfProject.Ideal I} {S : Set I} (hn : ¬ J.Small S) :
    ∃ T : Set I, T ⊆ S ∧ ¬ J.Small T ∧ ∃ ν : Cardinal.{r}, ν.IsRegular ∧
      PcfProject.HasTrueCofinality (frame a (J.localize T)) (PCF.length ν) := by
  obtain ⟨T,ν,ht,hpos,hν,_,⟨s⟩⟩ := local_pcf hr hp hn
  exact ⟨T,ht,hpos,ν,hν,tcf_of_scale a hν
    (s.toScale ((J.localize_isProper_iff T).mpr hpos))⟩

example (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) :
    covSize X κ θ σ = #X + sSup {r | ∃ ν, κ < ν ∧ ν ≤ #X ∧ ν.IsSingular ∧
      σ ≤ ν.ord.cof ∧ ν.ord.cof ≤ θ ∧ r = ppGamma ν θ σ} :=
  cov_pp hs hu hst ht hl

example (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ L) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ → revisedPower L κ = L :=
  revised_gch hm hu hl

example (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ →
      ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C ≤ κ) ∧
        ∀ S : Set X, #S ≤ κ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ ⋃₀ F = S :=
  revised_gch_exact hm hu hl
end CoveringConsumers

section SSConsumers
open Forcing MeasureTheory

example {X : Type*} [Countable X] (J : SetIdeal X) (h : J.ShelahSteprans)
    (F : ℕ → Set (Set X)) (hf : ∀ n, J.FinPositive (F n)) :
    ∃ b, J.Small b ∧ ∀ n, {s ∈ F n | s ⊆ b}.Infinite :=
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
    ¬ Katetov finiteSquare ((generatedIdeal A).localize s) :=
  (generated_weakP_local ha hs).not_finiteSquare

example {J : SetIdeal ℕ} (hj : J.Admissible) (ht : J.Tall) :
    ∃ A, MAD A ∧ ∀ s, InIdeal A s → J.Small s := by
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
  (orthogonal_rows_tfae hc).out 0 5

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

section MadConstructions
open MADTheory Invariants

example (h : R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨A,hs,hm⟩ := completely_separable_of_s_le_a h
  exact ⟨A,hs,hm,hs.card⟩

example (h : boundingNumber = 𝔠) :
    ∃ A, Tight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  tight_of_b_eq_c h

example : ∃ F : Set (ℕ → ℕ), #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ s : Set ℕ, s.Infinite → ∀ f : ℕ → ℕ, ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite := by
  obtain ⟨F,h,hc⟩ := exists_vanDouwen
  exact ⟨F,hc,h⟩

example (k : ℕ → Cardinal.{0}) (hk : ∀ n, k n ∈ madCardinals) :
    (⨆ n, k n) ∈ madCardinals := spectrum_countable_sup k hk

example {A : Set (Set ℕ)} (ha : ADFamily A) (s : Set ℕ) :
    IsCompact (closure (TBE.PsiSpace.nat '' s : Set (TBE.PsiSpace A))) ↔ InIdeal A s :=
  TBE.PsiSpace.compact_closure_iff ha

end MadConstructions

section PartitionConsumers
universe uPart

example (κ : Cardinal.{uPart}) (hk : ℵ₀ ≤ κ) :
    Arrow (Order.succ (2 ^ κ)) (Order.succ κ) κ := Arrow.erdosRado hk

example (κ : Cardinal.{uPart}) (hk : ℵ₀ ≤ κ) :
    ¬ Arrow (2 ^ κ) (Order.succ κ) 2 := Arrow.sierpinski hk

example (V : Type uPart) [Infinite V] (c : PairColoring V Bool) :
    (∃ s : Set V, #s = #V ∧ c.Monochromatic s false) ∨
    ∃ s : Set V, #s = ℵ₀ ∧ c.Monochromatic s true :=
  erdos_dushnik_miller c

example {V K : Type uPart} (κ : Cardinal.{uPart}) (hk : ℵ₀ ≤ κ) (hc : #K ≤ κ)
    (n : ℕ) (h : Order.succ (bethTower κ n) ≤ #V) :
    FiniteArrow V K (n+1) (Order.succ κ) := FiniteArrow.erdosRado hk hc n h

open Ordinal in
example : MixedArrow (ω ^ 2 : Ordinal.{uPart}) (ω ^ 2) 3 1 := MixedArrow.specker

end PartitionConsumers

section RelationalConsumers
open Invariants
universe uRel

example : pseudoIntersectionNumber ≤ towerNumber ∧ towerNumber ≤ distributivityNumber ∧
    distributivityNumber ≤ groupwiseDensityNumber ∧ groupwiseDensityNumber ≤ dominatingNumber :=
  ⟨tower_bounds.1,tower_bounds.2,groupwise_bounds⟩

example : DistributesBelow distributivityNumber := (distributes_iff _).mpr le_rfl

example (J : SetIdeal (Set ℕ)) (hj : SetIdeal.Admissible J) :
    Relational.bounding (SetIdeal.inclusion J) = SetIdeal.additivity J :=
  SetIdeal.bounding_inclusion J hj

example (b : ℕ → Type uRel) (s : Localization.Slalom b (fun _ => 0))
    (x : ∀ i, b i) : Localization.Avoid s x := by
  apply Localization.avoid_iff.mpr
  refine ⟨0,fun i _ hi => ?_⟩
  exact (Finset.card_pos.mpr ⟨_,hi⟩).not_ge (s.property i)

example : boundingNumber ≤ edNumber ∧ edNumber ≤ 𝔠 := ed_bounds

end RelationalConsumers

section FilterConsumers
open SetIdeal Invariants

example (J : SetIdeal ℕ) (hu : J.IsUltrafilterDual) (ha : Admissible J) :
    RamseyFilter (dual J) ↔ PPoint J ∧ QPoint J :=
  (ramsey_iff_selective hu ha).trans (selective_iff_points hu ha)

example {J K : SetIdeal ℕ} (h : RudinBlass J K) :
    FilterTukey (dual J) (dual K) ∧ (QFilter (dual K) → QFilter (dual J)) :=
  ⟨h.filterTukey,h.qFilter⟩

open PcfProject.Ideal in
example : Tall (product (finiteSet ℕ) (finiteSet ℕ)) ∧
    ¬ PIdeal (product (finiteSet ℕ) (finiteSet ℕ)) :=
  ⟨finiteSquare_tall,finiteSquare_not_pIdeal⟩

example : reapingNumber ≤ ultrafilterNumber ∧ ultrafilterNumber ≤ 𝔠 := ultrafilter_bounds

end FilterConsumers

section PrincipleConsumers
universe uPr
variable {X Y Z : Type uPr} [LinearOrder X]

example (T : LevelTree X Y) (U : LevelTree X Z) :
    #{b | (T.product U).Branch b} = #{b | T.Branch b} * #{b | U.Branch b} :=
  T.product_branches U

example [Nonempty X] (T : LevelTree X Y) (ht : T.IsTree) :
    T.Special ↔ T.AntichainPartition := LevelTree.special_iff_partition ht

variable [Infinite X] [WellFoundedLT X] [NoMaxOrder X]

example (hc : ℵ₀ < Order.cof X) (hi : ∀ x : X, #(Iic x) < Order.cof X) :
    PCF.Approachability X ↔ ¬ (PCF.approachabilityIdeal hc hi).IsProper :=
  PCF.approachability_iff_improper hc hi

example (hc : ℵ₀ < Order.cof X) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    {S T : Set X} (h : DiamondPlusOn S) (ht : Stationary T) (e : T ⊆ S) :
    DiamondOn T := h.star.diamond hc.ne' hi ht e

end PrincipleConsumers

section DiamondConsumers
universe uDS
example (S : Set (ℵ₁ : Cardinal.{uDS}).ord.ToType) (hd : DiamondOn S) :
    ∃ T : LevelTree (ℵ₁ : Cardinal.{uDS}).ord.ToType (Set (ℵ₁ : Cardinal.{uDS}).ord.ToType),
      T.Pruned ∧ T.Splits ∧ T.Aronszajn ∧ T.ChainCondition := hd.suslin

end DiamondConsumers

section ClubGuessingConsumers
universe uCG
open Ordinal
example {κ τ : Cardinal.{uCG}} (hk : κ.IsRegular) (ht : τ.IsRegular)
    (hlt : Order.succ κ < τ) {S : Set τ.ord.ToType} (hs : Stationary S)
    (hm : S ⊆ CofinalityPoints τ.ord.ToType κ) :
    ∃ C : τ.ord.ToType → Set τ.ord.ToType,
      (∀ δ ∈ S, ClubBelow (C δ) δ ∧ typeLT (C δ) = κ.ord) ∧
        ∀ E, IsClub E → Stationary {δ ∈ S | C δ ⊆ E} :=
  shelah_club_guessing hk ht hlt hs hm

example {τ : Cardinal.{uCG}} (ht : τ.IsRegular) (hlt : Order.succ ℵ₀ < τ) :
    ClubGuessingOn (CofinalityPoints τ.ord.ToType ℵ₀) ℵ₀ :=
  shelah_club_guessing isRegular_aleph0 ht hlt
    (cofinalityPoints_stationary isRegular_aleph0 ht ((Order.lt_succ _).trans hlt)) Subset.rfl

end ClubGuessingConsumers

section MoreInvariants
open Invariants
universe uInv

example : towerNumber.IsRegular ∧ distributivityNumber.IsRegular ∧
    boundingNumber.IsRegular ∧ boundingNumber ≤ dominatingNumber.ord.cof :=
  ⟨tower_regular,distributivity_regular,boundingNumber_regular,boundingNumber_le_cof_dominatingNumber⟩

example : reapingNumber ≤ independenceNumber ∧ independenceNumber ≤ 𝔠 := independence_bounds
example : boundingNumber ≤ permutationNumber ∧ permutationNumber ≤ 𝔠 := permutation_bounds

open Invariants.Generalized in
example (κ : Cardinal.{uInv}) (hk : κ.IsRegular) :
    κ < b κ ∧ (b κ).IsRegular ∧ b κ ≤ (d κ).ord.cof ∧ b κ ≤ r κ ∧ s κ ≤ d κ :=
  ⟨(domination_bounds hk).1,(domination_bounds hk).2.1,(domination_bounds hk).2.2.1,
    splitting_bounds hk⟩

end MoreInvariants

section SubmeasureConsumers
open SetIdeal MeasureTheory
open scoped NNReal ENNReal

example : densityZero.IsProper ∧ Tall densityZero ∧ PIdeal densityZero ∧
    AnalyticSet (codes densityZero) :=
  ⟨densityZero_proper, densityZero_tall, densityZero_pIdeal,
    (upperRatio_submeasure.exh_analytic_pIdeal upperRatio_lsc).1⟩

example (w : ℕ → ℝ≥0) (hw : ∑' i, (w i : ℝ≥0∞) = ∞) :
    (summableIdeal w).IsProper ∧ PIdeal (summableIdeal w) ∧
      MeasurableSet (codes (summableIdeal w)) :=
  ⟨(summable_proper w).mpr hw, summable_pIdeal w, (weight_submeasure w).fin_borel (weight_lsc w)⟩

end SubmeasureConsumers

section FilterTypes
open SetIdeal Invariants

example (X : Type*) [Infinite X] :
    ∃ U : Ultrafilter X, (∀ s ∈ U, #s = #X) ∧ ∀ G : Filter X, FilterTukey G (U : Filter X) := by
  obtain ⟨U,h,_,k⟩ := exists_uniform_tukey_max X
  exact ⟨U,h,k⟩

example {J K : SetIdeal ℕ} (hj : Admissible J) (hk : K.IsProper) :
    Tukey (MemberOrder (SetIdeal.product J K)) (MemberOrder J × (ℕ → MemberOrder K)) ∧
    Tukey (MemberOrder J × (ℕ → MemberOrder K)) (MemberOrder (SetIdeal.product J K)) :=
  ⟨product_tukey_upper J K, product_tukey_lower hj hk⟩

end FilterTypes

section SaturationConsumers
open SetIdeal
universe uSat

example {X : Type uSat} (J : SetIdeal X) (s t : Set X) :
    classOf J s = classOf J t ↔ J.Small (s \ t : Set X) ∧ J.Small (t \ s : Set X) :=
  classOf_eq J s t

example {X : Type uSat} (J : SetIdeal X) (s : Set X) :
    letI := quotientBoolean J
    classOf J sᶜ = (classOf J s)ᶜ := by
  letI := quotientBoolean J
  rfl

example {X : Type uSat} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
    (hc : Order.cof X ≠ ℵ₀) {S : Set X} (hd : DiamondOn S) :
    ¬ SetIdeal.Saturated ((PcfProject.nonstationaryIdeal X hc).localize S) (2 ^ #X) :=
  fun h => (lt_irrefl _) ((hd.saturation_iff hc S Subset.rfl _).mp h)

end SaturationConsumers

section PruningConsumers
universe uPrune
variable {X Y : Type uPrune} [LinearOrder X] [NoMaxOrder X] (T : LevelTree X Y)

example (hsize : #X = ℵ₁) (hc : Order.cof X = #X) (h : MartinFor X (X × Y)) :
    ¬ T.Suslin := T.martin_no_suslin hsize hc h

example [WellFoundedLT X] (hc : Order.cof X ≠ ℵ₀)
    (hi : ∀ i : X, #(Iic i) < Order.cof X) (hr : Order.cof X = #X) (hs : T.Suslin) :
    ∃ C : Set X, IsClub C ∧ #C = #X ∧ (T.prune.restrictLevels C).Pruned ∧
      (T.prune.restrictLevels C).Splits ∧ (T.prune.restrictLevels C).Suslin :=
  T.suslin_on_club hc hi hr hs

example [WellFoundedLT X] (hc : Order.cof X ≠ ℵ₀)
    (hi : ∀ i : X, #(Iic i) < Order.cof X) (hr : Order.cof X = #X) (hs : T.Suslin) :
    ∃ C : Set X, IsClub C ∧ #C = #X ∧
      ∃ U : LevelTree C (Set (C × Y)), U.Separated ∧ U.Pruned ∧ U.Splits ∧ U.Suslin :=
  T.suslin_normalization hc hi hr hs

end PruningConsumers

section SquareAP
open Ordinal
universe uAP

example {κ : Cardinal.{uAP}} (hk : ℵ₀ ≤ κ) (hw : WeakSquare κ) :
    PCF.Approachability (Order.succ κ).ord.ToType := hw.approachability hk

example {κ : Cardinal.{uAP}} (hk : ℵ₀ ≤ κ)
    (h : ¬ PCF.Approachability (Order.succ κ).ord.ToType) : ¬ JensenSquare κ :=
  fun hs => h (hs.approachability hk)

end SquareAP

section BooleanPreservation
open InfinitaryCombinatorics.Forcing Invariants

example {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B] {P : Set B}
    (d : DenseBasis P) (h : P.Countable) {F : Set (ℕ → ℕ)}
    (hu : Relational.Unbounded EventuallyLE F)
    {v : ℕ → ℕ → B} (hv : PartitionName v) :
    ∃ x ∈ F, rowsValue eventualTest v x = ⊥ :=
  d.preserves_unbounded ((le_aleph0_iff_set_countable.mpr h).trans_lt
    aleph0_lt_boundingNumber) hv hu

example {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B] {P : Set B}
    (d : DenseBasis P) (h : P.Countable) {S : Set (Set ℕ)} (hs : OmegaSplitting S)
    (v : ℕ → ℕ → B) (hv : ∀ i, InfiniteName (v i)) :
    ∃ s ∈ S, ∀ i, unsplitValue (v i) s = ⊥ :=
  d.preserves_omegaSplitting h hs v hv

end BooleanPreservation

section CohenConsumers
open InfinitaryCombinatorics.Forcing

example {I J X : Type} (h : ℵ₁ ≤ #X) (small : #J < #X)
    {v : J → X → Completion (Cohen.Poset I)} (hv : PartitionName v) :
    (⨅ x, ⨆ j, v j x) = ⊥ :=
  (Cohen.ccc I).noCollapse isRegular_aleph_one h small hv

example {I : Type} [Countable I] {S : Set (Set ℕ)} (hs : Invariants.OmegaSplitting S)
    (v : ℕ → ℕ → Completion (Cohen.Poset I)) (hv : ∀ i, InfiniteName (v i)) :
    ∃ s ∈ S, ∀ i, unsplitValue (v i) s = ⊥ :=
  cone_dense.preserves_omegaSplitting Cohen.countable_basis hs v hv

end CohenConsumers

section CohenValues
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (leStar (B := Cohen.Algebra I)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Cohen.Algebra I)) #I ∧
    DominatingValue InfiniteName (fun _ => True) (splits (B := Cohen.Algebra I)) ℵ₁ ∧
    BoundingValue InfiniteName (fun _ => True) (splits (B := Cohen.Algebra I)) #I :=
  ⟨Cohen.bounding big,Cohen.dominating big pow,Cohen.splitting big,Cohen.reaping big pow⟩

example {I : Type} (x s : Set ℕ) :
    splits (checkSubset (Cohen.Algebra I) x) (checkSubset (Cohen.Algebra I) s) = ⊤ ↔
      R0.Splits s x := splits_check x s

end CohenValues

section GoodnessConsumers
open InfinitaryCombinatorics.Forcing Invariants

example {I : Type} {F : Set (ℕ → ℕ)}
    (h : Relational.Unbounded EventuallyLE F)
    {v : ℕ → ℕ → Completion (Cohen.Poset I)} (hv : PartitionName v) :
    ∃ x ∈ F, leStar (checkName _ x) v = ⊥ := by
  have g : GoodAt EventuallyLE ℵ₁ (rowsValue eventualTest v) :=
    Cohen.rows_good I eventualTest v hv
  obtain ⟨x,hx,miss⟩ := g.unbounded (aleph_one_le_iff.mpr aleph0_lt_boundingNumber) h
  exact ⟨x,hx,(leStar_ground x hv).trans miss⟩

end GoodnessConsumers

section BoundingConsumers
open InfinitaryCombinatorics.Forcing

example {B : Type} [CompleteBooleanAlgebra B] (h : SacksProperty B)
    (F : Set (ℕ → ℕ)) (hF : Invariants.Relational.Dominates Invariants.EventuallyLE F) :
    PreservesDom B F :=
  (sacks_iff.mp h).1.dominating hF

example (F : Set (ℕ → ℕ)) :
    ¬ PreservesDom (Cohen.Algebra Unit) F ∧ ¬ LaverProperty (Cohen.Algebra Unit) :=
  ⟨Cohen.no_ground_dom F,Cohen.not_laver Unit⟩

end BoundingConsumers

section CohenTailConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName
      (tailValue (B := Cohen.Algebra I) (caught id)) #I :=
  (Cohen.localization_values (h := id) (fun i => ⟨i+1,fun _ hi => hi⟩) big pow).2

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName
      (tailValue (B := Cohen.Algebra I) (avoided (fun _ => 1))) ℵ₁ :=
  (Cohen.anti_localization_values (h := fun _ => 1) (fun _ => Nat.zero_lt_one) big pow).1

end CohenTailConsumers

section FiniteStemConsumers
open InfinitaryCombinatorics.Forcing Invariants

example {F : Set (ℕ → ℕ)} (hu : Relational.Unbounded EventuallyLE F)
    {v : ℕ → ℕ → Completion EventuallyDifferent.Poset} (hv : PartitionName v) :
    ∃ f ∈ F, leStar (checkName _ f) v = ⊥ :=
  EventuallyDifferent.sigmaFrechet.unbounded hu hv

example (F : Set (ℕ → ℕ)) :
    ∃ v : ℕ → ℕ → Completion Hechler.Poset, PartitionName v ∧
      (⨅ f ∈ F, leStar (checkName _ f) v) = ⊤ :=
  ⟨_,Hechler.large.free.partition,Hechler.bounds_ground F⟩

end FiniteStemConsumers

section FrechetKnasterConsumers
open InfinitaryCombinatorics.Forcing

example {A : Set (Set ℕ)} (ad : ADFamily A) (s : StrongMd ℵ₁ A)
    {v : ℕ → Completion EventuallyDifferent.Poset} (hv : InfiniteName v) :
    MAD A ∧ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  ⟨s.mad aleph0_lt_aleph_one ad,
    FrechetKnaster.preserves_md isRegular_aleph_one aleph0_lt_aleph_one
      (EventuallyDifferent.sigmaFrechet.knaster_at isRegular_aleph_one aleph0_lt_aleph_one) s hv⟩

end FrechetKnasterConsumers

section RandomConsumers
open InfinitaryCombinatorics.Forcing Invariants

example {S : Set ℕ} (h : S.Infinite) :
    splits (checkSubset Random.Algebra S) Random.splitter = ⊤ :=
  Random.splits_ground h

example :
    BoundingValue PartitionName PartitionName (leStar (B := Random.Algebra)) boundingNumber ∧
    DominatingValue PartitionName PartitionName (leStar (B := Random.Algebra)) dominatingNumber :=
  (Random.values Cichon.law).2

example {A : Set (Set ℕ)} (s : StrongMd ℵ₁ A)
    {v : ℕ → Random.Algebra} (hv : InfiniteName v) : (⨅ a : A, finiteOn v a.val) = ⊥ :=
  FrechetKnaster.preserves_md isRegular_aleph_one aleph0_lt_aleph_one
    ((Random.sigmaFrechet Cichon.law).knaster_at isRegular_aleph_one aleph0_lt_aleph_one) s hv

end RandomConsumers

section RandomProductConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) :
    DominatingValue (fun v : ℕ → ℕ → Random.Product.Algebra I => ∀ n, InfiniteName (v n))
      (fun _ => True) (fun v s => ⨅ n, splits (v n) s) ℵ₁ :=
  StrongSplitting.omega_splitting (splitter := Random.Product.splitter)
    (fun {_} => Random.Product.few_unsplit) big

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue InfiniteName (fun _ => True) (splits (B := Random.Product.Algebra I)) #I :=
  Random.Product.reaping big pow

end RandomProductConsumers

section LargeFamilyConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    UltraValue (Cohen.Algebra I) #I ∧
    Independent.IndependenceValue (Cohen.Algebra I) #I :=
  ⟨Cohen.ultra big pow,Cohen.independence big pow⟩

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    UltraValue (Random.Product.Algebra I) #I ∧
    Independent.IndependenceValue (Random.Product.Algebra I) #I :=
  ⟨Random.Product.ultra big pow,Random.Product.independence big pow⟩

example (F : Set (Set ℕ)) :
    (UltraBase (B := Prop) F ↔ Invariants.UltrafilterBase F) ∧
    (Independent.MaxIndependent (B := Prop) F ↔ Maximal PaperLib.IsIndependentFamily F) :=
  ⟨prop_ultra F,Independent.prop_max F⟩

end LargeFamilyConsumers

section RandomTailConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName
        (tailValue (B := Random.Product.Algebra I) different) #I ∧
    DominatingValue PartitionName PartitionName
        (tailValue (B := Random.Product.Algebra I) different) ℵ₁ :=
  Random.Product.ed_values big pow

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName
        (tailValue (B := Random.Product.Algebra I) (caught id)) #I ∧
    DominatingValue PartitionName PartitionName
        (tailValue (B := Random.Product.Algebra I) (avoided Nat.succ)) ℵ₁ :=
  ⟨(Random.Product.localization_values (h := id) (fun i => ⟨i+1,fun _ l => l⟩) big pow).2,
    (Random.Product.anti_localization_values Nat.succ_pos big pow).2⟩

example : OmegaBounding (Random.Product.Algebra Unit) ∧
    ¬ LaverProperty (Random.Product.Algebra Unit) :=
  ⟨Random.bounding _,Random.Product.not_laver Unit⟩

end RandomTailConsumers

section LocalizerConsumers
open InfinitaryCombinatorics.Forcing

example : SigmaLinked (Localizer.Poset id) ∧ ¬ SigmaCentered (Localizer.Poset id) ∧
    ¬ SigmaFrechetLinked (Localizer.Poset id) := by
  have grow : Localizer.Grows id := fun i => ⟨i+1,fun _ l => l⟩
  exact ⟨Localizer.sigmaLinked grow,Localizer.not_sigmaCentered grow,
    Localizer.not_sigmaFrechet grow⟩

example {h : ℕ → ℕ} (grow : Localizer.Grows h) (f : ℕ → ℕ) :
    tailValue (caught h) (checkName _ f) (Localizer.generic h) = ⊤ ∧
    leStar (checkName _ f) (Localizer.real h) = ⊤ :=
  ⟨Localizer.captures grow f,(Localizer.dominates grow f).2⟩

end LocalizerConsumers

section SlalomTransferConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    {h : ℕ → ℕ} (hs : {n | 0 < h n}.Infinite) :
    BoundingValue PartitionName PartitionName
      (tailValue (B := Random.Product.Algebra I) (avoided h)) #I ∧
    DominatingValue PartitionName PartitionName
      (tailValue (B := Random.Product.Algebra I) (avoided h)) ℵ₁ :=
  SlalomBlocks.transfer hs (Random.Product.ed_values big pow)

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    {h : ℕ → ℕ} (hs : {n | 0 < h n}.Infinite) :
    BoundingValue PartitionName PartitionName
      (tailValue (B := Cohen.Algebra I) (avoided h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName
      (tailValue (B := Cohen.Algebra I) (avoided h)) #I :=
  SlalomBlocks.transfer hs (Cohen.ed_values big pow)

example {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B] :
    ¬ NameGT PartitionName PartitionName (tailValue (B := B) different)
      PartitionName PartitionName (tailValue (avoided (fun _ => 0))) := by
  rw [SlalomBlocks.ed_le_anti_iff]
  simp

end SlalomTransferConsumers

section LinkedProductConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} [Finite I] : SigmaFrechetLinked (I → EventuallyDifferent.Poset) :=
  SigmaFrechetLinked.pi (P := fun _ : I => EventuallyDifferent.Poset)
    (fun _ => EventuallyDifferent.sigmaFrechet)

variable {I : Type} {P : I → Type} [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
  {κ : Cardinal} (reg : κ.IsRegular) (unc : ℵ₀ < κ) (factors : ∀ i, SigmaFrechetLinked (P i))

include reg unc factors in
example {A : Set (Set ℕ)} (ad : ADFamily A) (s : StrongMd κ A)
    {v : ℕ → Completion (FSProduct.Poset P)} (hv : InfiniteName v) :
    MAD A ∧ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  ⟨s.mad unc ad,FrechetKnaster.preserves_md reg unc (FSProduct.of_sigma reg unc factors) s hv⟩

include reg unc factors in
example {J : Type} {x : J → ℕ → ℕ} (hx : Invariants.Relational.Strong Invariants.EventuallyLE κ x)
    {v : ℕ → ℕ → Completion (FSProduct.Poset P)} (hv : PartitionName v) :
    #{j | leStar (checkName _ (x j)) v ≠ ⊥} < κ :=
  FrechetKnaster.strong reg unc (FSProduct.of_sigma reg unc factors) hx hv

end LinkedProductConsumers

section CohenMADConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} {A : Set (Set ℕ)} (ht : MADTheory.Tight A)
    (w : ℕ → ℕ → Cohen.Algebra I) {p : Cohen.Algebra I} (nz : p ≠ ⊥)
    (pos : ∀ j, PositiveBelow A p (w j)) :
    ∃ b, InIdeal A b ∧ ∀ j, p ≤ meetValue (w j) b :=
  Cohen.preserves_tight ht w nz pos

example {B : Type} [CompleteBooleanAlgebra B] {f : ℕ → ℕ → B} (h : ADNames f) :
    ∃ v, InfiniteName v ∧ ∀ i, infiniteValue (v ⊓ f i) = ⊥ :=
  h.diagonal

example {I : Type} (big : ℵ₁ < #I) (pow : #I ^ ℵ₀ = #I) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    MADValue (Cohen.Algebra I) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Cohen.Algebra I)) #I ∧
    UltraValue (Cohen.Algebra I) #I ∧
    Independent.IndependenceValue (Cohen.Algebra I) #I :=
  ⟨Cohen.mad I ch,Cohen.dominating big.le pow,Cohen.ultra big.le pow,
    Cohen.independence big.le pow⟩

end CohenMADConsumers

section BoundingMadConsumers
open InfinitaryCombinatorics.Forcing

example (κ : Cardinal) : MADValue Prop κ ↔ κ = MADTheory.almostDisjointnessNumber :=
  prop_mad

example {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B] {κ μ : Cardinal}
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (a : MADValue B μ) : κ ≤ μ :=
  bounding_le_madValue b a

example {h : ℕ → ℕ} (grow : Localizer.Grows h) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    MADValue (Localizer.Algebra h) ℵ₁ :=
  (Localizer.sigmaLinked grow).knaster.ccc.mad_ch (Localizer.size h) ch

example {I : Type} (size : #I = 𝔠) (bc : Invariants.boundingNumber = 𝔠) :
    DominatingValue InfiniteName (fun _ => True)
      (splits (B := Random.Product.Algebra I)) ℵ₁ ∧
    MADValue (Random.Product.Algebra I) 𝔠 :=
  ⟨Random.Product.splitting (aleph_one_le_continuum.trans size.ge),
    Random.Product.mad size bc⟩

end BoundingMadConsumers

section RelativeGoodConsumers
open InfinitaryCombinatorics.Forcing
variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

example {I : Type} (e : CompleteLatticeHom A (Random.Product.Algebra I)) :
    RelativeGood (D := fun _ => ℕ) (E := fun _ => ℕ) (fun _ => (· ≤ ·)) ℵ₁ e :=
  ((Random.bounding (Random.Product.prob I)).relative e).good
    (Random.ccc _).completion aleph0_lt_aleph_one

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    {e : CompleteLatticeHom (Cohen.Algebra I) B} (rel : RelativeBounding e)
    (cc : ChainCondition ℵ₁ B) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I :=
  ⟨rel.bounding_value cc (Cohen.bounding big),
    rel.dominating_value cc (Cohen.dominating big pow)⟩

example [Nontrivial B] {e : CompleteLatticeHom A B} {P : Set B} (d : DenseOver e P)
    (small : P.Countable) (h : ℕ → ℕ) :
    RelativeGood (avoided h) ℵ₁ e :=
  d.relative_good (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr small)) _

end RelativeGoodConsumers

section ProductProjectionConsumers
open InfinitaryCombinatorics.Forcing

example {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] [Nonempty Q] [Nonempty S]
    (p : P) (q : Q) (s : S) :
    project ((Product.snd S (P × Q)).embed.comp (Product.fst P Q).embed)
      (cone (s,(p,q))) = cone p := by
  rw [← (Product.fst P Q).embed_comp (Product.snd S (P × Q))]
  exact ((Product.fst P Q).comp (Product.snd S (P × Q))).project_cone _

example (I J : Type) (h : ℕ → ℕ) :
    RelativeGood (caught h) ℵ₁
      (Product.fst (Random.Poset (Random.Product.prob I)) (Cohen.Poset (J × ℕ))).embed :=
  Cohen.relative_good (Random.ccc _) _ _

end ProductProjectionConsumers
