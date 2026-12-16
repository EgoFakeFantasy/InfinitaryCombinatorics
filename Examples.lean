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

-- The finite stem need not itself be a subset of the chosen diagonal.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (V : Finset ℕ → Set ℕ)
    (h : ∀ D : Finset (Finset ℕ), ¬ InIdeal A (⋂ u ∈ D, V u)) :
    ∃ x, ¬ InIdeal A x ∧ x ⊆ V ∅ ∧ ∀ u : Finset ℕ, ∀ hu : u.Nonempty,
      u.max' hu ∈ x → ∀ n ∈ x, u.max' hu < n → n ∈ V u :=
  (MADTheory.generated_happy ha).2 V h

example {A : Set (Set ℕ)} (ha : MAD A) :
    ¬ InIdeal A univ ∧ (∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ InIdeal A t) ∧
      ¬ (generatedIdeal A).IsUltrafilterDual ∧ SetIdeal.Happy (generatedIdeal A) :=
  MADTheory.mathias_mad ha

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) {s : Set ℕ} (hs : ¬ InIdeal A s)
    {L : Type*} [Finite L] (c : PairColoring ℕ L) :
    ∃ t ⊆ s, ¬ InIdeal A t ∧ ∃ k, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → c.color i j = k :=
  (MADTheory.generated_happy ha).ramsey hs c

-- A prescribed finite stem; continuations need not be positive.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    {C : Set (Set ℕ)}
    (hc : MeasureTheory.AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ C})
    (a : Finset ℕ) {x : Set ℕ} (hx : ¬ InIdeal A x) :
    ∃ y ⊆ x, ¬ InIdeal A y ∧
      ((∀ z ⊆ y, z.Infinite → (↑a : Set ℕ) ∪ z ∈ C) ∨
       (∀ z ⊆ y, z.Infinite → (↑a : Set ℕ) ∪ z ∉ C)) :=
  (MADTheory.generated_happy ha).analytic_ramsey hc a x hx

example {J : SetIdeal ℕ} (hh : SetIdeal.Happy J)
    {C : List ℕ → Set (Set ℕ)} (hc : ∀ v, SetIdeal.CompletelyRamsey J (C v))
    (a : Finset ℕ) {x : Set ℕ} (hx : J.Positive x) :
    ∃ y ⊆ x, J.Positive y ∧
      ((∀ z ⊆ y, z.Infinite → ∃ b : ℕ → ℕ, ∀ n, (↑a : Set ℕ) ∪ z ∈ C (SetIdeal.word b n)) ∨
       (∀ z ⊆ y, z.Infinite → ¬ ∃ b : ℕ → ℕ, ∀ n, (↑a : Set ℕ) ∪ z ∈ C (SetIdeal.word b n))) :=
  hh.ramsey_souslin hc a x hx

example {A : Set (Set ℕ)} (ha : MAD A) :
    ¬ MeasureTheory.AnalyticSet {w : ℕ → Bool | InIdeal A {i | w i = true}} ∧
    ¬ MeasureTheory.AnalyticSet {w : ℕ → Bool | ¬ InIdeal A {i | w i = true}} :=
  MADTheory.mad_ideal_nonanalytic ha

-- An arbitrary analytic cover of a single AD family; the blocks may overlap.
example {ι : Type} (F : ι → Set (Set ℕ)) (h : MAD (⋃ i, F i))
    (hc : ∀ i, MeasureTheory.AnalyticSet {w : ℕ → Bool | {k | w k = true} ∈ F i}) :
    Invariants.distributivityNumber ≤ #ι :=
  MADTheory.distributivity_le_analytic_index h hc

example (B : Set (Set (Set ℕ))) (ha : ADFamily (⋃₀ B))
    (hc : ∀ D ∈ B, MeasureTheory.AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ D})
    (hb : #B < Invariants.distributivityNumber)
    (x : Set ℕ) (hx : ¬ InIdeal (⋃₀ B) x) :
    ∃ y ⊆ x, y.Infinite ∧ ∀ a ∈ ⋃₀ B, (y ∩ a).Finite :=
  MADTheory.analytic_cover_escape ha hc hb hx

example :
    ℵ₁ ≤ Invariants.distributivityNumber ∧
    Invariants.distributivityNumber ≤ MADTheory.analyticMADNumber ∧
    MADTheory.analyticMADNumber ≤ MADTheory.borelMADNumber ∧
    MADTheory.borelMADNumber ≤ MADTheory.almostDisjointnessNumber :=
  MADTheory.analytic_cover_bounds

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

section OrdinalTrichotomyConsumers
open PCF
universe w₁

example {I : Type w₁} [Infinite I] {J : PcfProject.Ideal I}
    {θ : Cardinal.{w₁}} (hr : θ.IsRegular) (hs : Order.succ #I < θ)
    {d : Point θ → I → Ordinal.{w₁}}
    (inc : ∀ ⦃x y⦄, x < y → J.Eventually fun i => d x i < d y i) :
    (∃ h : I → Ordinal.{w₁},
      ((∀ x, J.Eventually fun i => d x i < h i) ∧
        ∀ g : I → Ordinal.{w₁}, (J.Eventually fun i => g i < h i) →
          ∃ x, J.Eventually fun i => g i < d x i) ∧
      ∀ i, #I < (h i).cof) ∨
    (∃ (S : I → Set Ordinal.{w₁}) (U : PcfProject.Ideal I),
      (∀ i, #(S i) ≤ lift.{w₁+1} #I) ∧ U.IsUltrafilterDual ∧ PcfProject.Ideal.Le J U ∧
      ∀ x, ∃ (g : I → Ordinal.{w₁}) (y : Point θ), (∀ i, g i ∈ S i) ∧
        (U.Eventually fun i => d x i < g i) ∧ (U.Eventually fun i => g i < d y i)) ∨
    (∃ g : I → Ordinal.{w₁}, ∀ x, ∃ y > x,
      ¬ J.Small (fun i => g i < d y i ∧ ¬ g i < d x i)) := by
  simpa only [OrdinalProduct.Good, OrdinalProduct.ExactUpper, OrdinalProduct.Upper,
    OrdinalProduct.Chaotic, OrdinalProduct.LtMod, OrdinalProduct.Ugly, Cardinal.lift_succ,
    Order.succ_le_iff, Order.lt_succ_iff] using
      OrdinalProduct.shelah_trichotomy (J := J) (d := d) hr hs inc

end OrdinalTrichotomyConsumers

section LadderConsumers
open PCF PcfProject
universe w₄

example {I : Type w₄} {a : I → Cardinal.{w₄}} {J : Ideal I}
    {μ θ : Cardinal.{w₄}} (hm : μ.IsSingular) (hi : #I < μ)
    (hr : ∀ i, (a i).IsRegular) (hb : ∀ i, a i < μ)
    (hj : J.IsProper) (he : ∀ ρ < μ, J.Eventually fun i => ρ < a i)
    (hθ : θ.IsRegular) (ht : μ < θ)
    (hd : ∀ X : Type w₄, #X < θ → ∀ g : X → Section a,
      ∃ b : Section a, ∀ x, J.Eventually fun i => g x i < b i) :
    ∃ b : I → Cardinal.{w₄}, (∀ i, (b i).IsRegular ∧ b i ≤ a i) ∧
      (∀ ρ < μ, J.Eventually fun i => ρ < b i) ∧
      ∃ s : Point θ → Section b,
        (∀ ⦃x y⦄, x < y → J.Eventually fun i => s x i < s y i) ∧
        ∀ g : Section b, ∃ x, J.Eventually fun i => g i < s x i := by
  have hdir : (frame a J).PointwiseStrictDirectedBelow θ := by
    intro X hx g
    obtain ⟨b,h⟩ := hd X hx g
    exact ⟨b,fun x => J.eventually_mono (h x) fun _ h => ⟨h.le,h.not_ge⟩⟩
  obtain ⟨b,hr',hb',he',hc⟩ :=
    OrdinalProduct.profile_of_directed hm hi hr hb hj he hθ ht hdir
  exact ⟨b,fun i => ⟨hr' i,hb' i⟩,he',(tcf_iff_strict_sequence hr' hj hθ).mp hc⟩
end LadderConsumers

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

section GammaConsumers
open PCF PcfProject
universe w₂
variable {μ θ σ τ ρ : Cardinal.{w₂}}

example (hm : μ.IsSingular) (hr : ρ < μ) (h : GammaRep μ ρ σ τ) :
    μ < τ ∧ τ.IsRegular ∧ ∃ (I : Type w₂) (a : I → Cardinal.{w₂}) (J : Ideal I),
      #I < Order.succ ρ ∧ Function.Injective a ∧ (∀ i, (a i).IsRegular) ∧
      (∀ i, #I < a i) ∧ (∀ i, a i < μ) ∧ J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
      (∀ ν < μ, J.Eventually fun i => ν < a i) ∧
      (∃ d : Point τ → Section a,
        (∀ ⦃x y⦄, x < y → J.Eventually fun i => d x i < d y i) ∧
        ∀ g : Section a, ∃ x, J.Eventually fun i => g i < d x i) ∧
      (Possible a τ ∧ ∀ ν, Possible a ν → ν ≤ τ) := by
  obtain ⟨_,hlt,ht,I,a,J,hi,hin,ha,hp,hb,hj,hc,he,hq,hmax⟩ :=
    (gammaRepresentable_succ_iff hm hr).mpr h
  exact ⟨hlt,ht,I,a,J,hi,hin,ha,hp,hb,hj,hc,he,
    (tcf_iff_strict_sequence ha hj ht).mp hq,hmax.1,fun _ hv => hmax.2 hv⟩

example (hm : μ.IsSingular) (hθ : θ ≤ μ) :
    GammaRepresentable μ θ σ τ ↔ ∃ ρ < θ, GammaRep μ ρ σ τ :=
  gammaRepresentable_iff hm hθ

example (hm : μ.IsSingular) :
    ppGammaStrict μ (Order.succ μ.ord.cof) ℵ₀ = pseudopower μ :=
  ppGammaStrict_cof hm
end GammaConsumers

section GammaLimits
open PCF PcfProject
universe w₃
variable {μ θ σ τ : Cardinal.{w₃}}

example {I : Type w₃} {a : I → Cardinal.{w₃}} {J : Ideal I}
    (hm : μ.IsSingular) (hθ : θ ≤ μ) (hr : θ.IsRegular) (hi : #I < θ)
    (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ)
    (h : ∀ i, GammaRepresentable μ θ σ (a i)) (ht : τ.IsRegular)
    (s : Point τ → Section a)
    (hs : ∀ ⦃x y⦄, x < y → J.Eventually fun i => s x i < s y i)
    (hco : ∀ g : Section a, ∃ x, J.Eventually fun i => g i < s x i) :
    GammaRepresentable μ θ σ τ :=
  GammaRepresentable.closed hm hθ hr hi hj hc h ht
    ((tcf_iff_strict_sequence (fun i => (h i).2.2.1) hj ht).mpr ⟨s,hs,hco⟩)

example (hm : μ.IsSingular) (hθ : θ ≤ μ) (hr : θ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (ht : τ.IsRegular) (hlt : μ < τ)
    (hu : ∀ ρ < μ, ∃ ν < μ, ρ < ν ∧ ν.IsSingular ∧ σ ≤ ν.ord.cof ∧
      ν.ord.cof < θ ∧ θ < ν ∧ GammaRepresentable ν θ σ τ) :
    GammaRepresentable μ θ σ τ := by
  apply GammaRepresentable.continuous hm hθ hr hlo hhi ht hlt
  intro ρ hρ
  obtain ⟨ν,hν,hρν,_,_,_,_,h⟩ := hu ρ hρ
  exact ⟨ν,hν,hρν,h⟩
end GammaLimits

section GammaIntervals
open PCF
universe w₅
variable {μ η θ σ τ ν : Cardinal.{w₅}}

example (hm : μ.IsSingular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    GammaRepresentable μ θ σ (Order.succ μ) ∧
      ∀ τ, GammaRepresentable μ θ σ τ → ∀ ν, ν.IsRegular → μ < ν → ν ≤ τ →
        GammaRepresentable μ θ σ ν :=
  ⟨GammaRepresentable.succ hm hlo hhi,fun _ h _ => h.no_holes⟩

example (h : GammaRepresentable μ θ σ τ) (hη : η.IsSingular) (hθ : θ ≤ η)
    (hr : θ.IsRegular) (hlt : η < μ) (hu : μ ≤ ppGammaStrict η θ σ) :
    GammaRepresentable η θ σ τ ∧ ppGammaStrict μ θ σ ≤ ppGammaStrict η θ σ :=
  ⟨h.inverse_mono hη hθ hr hlt hu,ppGammaStrict_inverse_mono hη hθ hr hlt hu⟩

example (hm : μ.IsSingular) (hl : μ ≤ ν) :
    GammaRepresentable μ θ σ (Order.succ ν) ↔ ν < ppGammaStrict μ θ σ :=
  gammaRepresentable_succ_target_iff hm hl
end GammaIntervals

section GammaSpectrum
open PCF
universe w₆
variable {μ θ σ : Cardinal.{w₆}}

example (hm : μ.IsSingular) (hlt : θ < μ) (hr : θ.IsRegular) (hlo : σ ≤ μ.ord.cof)
    (hhi : μ.ord.cof < θ) :
    (¬∃ ξ < μ, ∀ η, ξ < η → η < μ → η.IsSingular → σ ≤ η.ord.cof →
      η.ord.cof < θ → ppGammaStrict η θ σ < μ) ↔
      ∀ ξ < μ, ∃ η, ξ < η ∧ η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧
        θ < η ∧ η < μ ∧ EventuallyGammaClosed η θ σ ∧
        {τ | GammaRepresentable μ θ σ τ} =
          {τ | GammaRepresentable η θ σ τ} \ Set.Iio (Order.succ μ) := by
  change (¬EventuallyGammaClosed μ θ σ) ↔ _
  rw [pseudopower_dichotomy hm hlt hr hlo hhi]
  simp only [gammaPoints,Set.mem_setOf_eq,Set.ext_iff,Set.mem_diff,Set.mem_Iio,
    not_lt,Order.succ_le_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => by
    simp only [and_comm,and_left_comm]

example (hm : μ.IsSingular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    {η} (he : η ∈ gammaPoints μ θ σ) :
    ppGammaStrict μ θ σ = ppGammaStrict η θ σ :=
  ppGammaStrict_eq_of_mem_gammaPoints hm hlo hhi he
end GammaSpectrum

section CompleteSpectra
open PCF PcfProject
universe w₇
variable {I X : Type w₇} {a : I → Cardinal.{w₇}} {b : X → Cardinal.{w₇}}
  {S B : Set I} {τ σ : Cardinal.{w₇}}

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (hb : ∀ x, CompletePossible (fun i : S => a i.val) σ (b x))
    (h : CompletePossible b σ τ) :
    ∃ J : Ideal I, J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧ J.Eventually S ∧
      HasTrueCofinality (frame a J) (length τ) :=
  (CompleteOn.compose hr hp (fun x => (completePossible_restrict_iff hr S).mp (hb x)) h).2

example (hg : Generates a τ B) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    CompletePossible (fun i : S => a i.val) σ τ ↔
      ¬ (completion (belowIdeal a τ) hs).Small (S ∩ B : Set I) :=
  (completePossible_restrict_iff hr S).trans (hg.completeOn_iff hr hp hs)
end CompleteSpectra

section GammaAccess
open PCF
universe w₈
variable {I : Type w₈} {a : I → Cardinal.{w₈}} {μ θ σ ξ τ : Cardinal.{w₈}}

example (hm : μ.IsSingular) (ht : θ < μ) (hr : θ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    EventuallyGammaClosed μ θ σ ↔ ∃ ξ, GammaInaccessibleBeyond μ θ σ ξ :=
  eventuallyGammaClosed_iff_inaccessible hm ht hr hlo hhi

example (h : GammaClosedBeyond μ θ σ ξ) (hm : μ.IsSingular) (ht : θ.IsRegular)
    (hl : θ ≤ ξ) (hi : #I < θ) (hr : ∀ i, (a i).IsRegular)
    (hb : ∀ i, a i ∈ Ioo ξ μ) (hu : μ ≤ τ) (hw : CompletePossible a σ τ) :
    GammaRepresentable μ θ σ τ :=
  (h.inaccessible ht hl).representable hm hl hi hr (fun i => (hb i).1)
    (fun i => (hb i).2) hu hw
end GammaAccess

section StrictCovPP
open PCF
universe w₉
variable {X : Type w₉} {μ θ σ : Cardinal.{w₉}}

example (hX : #X = μ) (ht : θ ≤ μ) :
    ppGammaStrict μ θ ℵ₀ ≤ strictCov X μ θ ℵ₀ :=
  pp_le_strictCov hX ht one_lt_aleph0

example (hX : #X = μ) (hm : μ.IsSingular) (ht : θ < μ) (hr : θ.IsRegular)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    strictCov X μ θ σ = ppGammaStrict μ θ σ :=
  strictCov_eq_pp hX hm ht hr hs hu hlo hhi

example (hX : #X = μ) (hm : μ.IsSingular) (ht : θ < μ) (hr : θ.IsRegular)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ∃ κ < μ, strictCov X (Order.succ κ) θ σ = strictCov X μ θ σ := by
  obtain ⟨κ,hκ,_,h⟩ := strictCov_stabilizes hX hm ht hr hs hu hlo hhi
  exact ⟨κ,hκ,(h κ le_rfl hκ).trans (strictCov_eq_pp hX hm ht hr hs hu hlo hhi).symm⟩
end StrictCovPP

section ContinuousCuts
open PCF PcfProject
universe w₁₀
variable {I : Type w₁₀} {a : I → Cardinal.{w₁₀}} {δ τ : Cardinal.{w₁₀}} {J : Ideal I}

example (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hp : ∀ i, δ < a i) (hi : #I < δ) (ht : τ.IsRegular) (hl : δ < τ)
    (s : PointwiseStrictScale (frame a J) (length τ)) :
    ∃ e : Point τ → Section a, ∀ H : Section a → Section a,
      ∃ (r : Point δ → Section a) (c : Section a) (z : Point τ),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
        (∀ t i, H (r t) i < c i) ∧ J.Eventually (fun i => e z i = c i) := by
  obtain ⟨e,F,he⟩ := read_continuous_cut hd hi ht hl s
  refine ⟨e,fun H => ?_⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨t₀⟩ := point_nonempty hd
  obtain ⟨r,c,hc,h⟩ := continuous_history hr hd hp (fun _ _ v i => max (F v i) (H v i))
  have hbound (t i) : max (F (r t) i) (H (r t) i) < c i := by
    obtain ⟨u,hu⟩ := exists_gt t
    exact (h t u hu i).trans ((hc i).lt u)
  obtain ⟨z,hz⟩ := he r c hc ⟨t₀,fun t _ i => (le_max_left _ _).trans_lt (hbound t i)⟩
  exact ⟨r,c,z,hc,fun t i => (le_max_right _ _).trans_lt (hbound t i),hz⟩
end ContinuousCuts

section AdaptiveLadders
open PCF PcfProject
universe w₁₁
variable {I X : Type w₁₁} {a : I → Cardinal.{w₁₁}} {b : X → Cardinal.{w₁₁}}
  {δ : Cardinal.{w₁₁}}

example (hr : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (pick : List (Section a × Section b) → X) :
    ∃ e : ∀ x, Point (b x) → Section a,
      ∀ F : (ℕ → Section a × Section b) → Section a,
      ∃ (v : ℕ → Section a × Section b) (q : Section b),
        (∀ n x, rank (v n).1 x < (v n).2 x) ∧
        ∀ n i, let x := pick (pastPairs v n)
               (v n).1 i < f x ((v n).2 x) i → F v i < e x (q x) i := by
  obtain ⟨e,he⟩ := adaptive_envelope hr hb hd hu hi ha hX rank f
  refine ⟨e,fun F => ?_⟩
  obtain ⟨v,c,w,q,_,hv,hc,hf,_⟩ := he (fun l => {pick l})
    (fun _ => by simpa using one_lt_aleph0.trans_le hd.aleph0_le) F (fun _ => id)
  exact ⟨v,q,hv,fun n i h => (hf i).trans_le (hc n _ (mem_singleton _) i h)⟩
end AdaptiveLadders

section CompleteProjection
open PCF PcfProject
universe w₁₂
variable {I X : Type w₁₂} {a : I → Cardinal.{w₁₂}} {b : X → Cardinal.{w₁₂}}
  {δ σ τ : Cardinal.{w₁₂}}

example (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a σ τ)
    (hb : ∀ x, (b x).IsRegular) (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a)
    (S : Set X) (hs : #S < δ)
    (hcov : ∀ v : Section a, ∀ w : Section b, (∀ x, rank v x < w x) →
      ∀ i, ∃ x ∈ S, v i < f x (w x) i) :
    ∃ ν ≥ τ, CompletePossible (fun x : S => b x.val) σ ν := by
  obtain ⟨v,_,hp⟩ := complete_projection hr ht hb hd hu hi ha hX rank f
    (fun _ => S) (fun _ => hs)
    (fun v hv i => ⟨0,hcov _ _ (hv 0) i⟩)
  have h : visited (fun _ => S) v = S := by
    ext x
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec,fun h => mem_iUnion.mpr ⟨0,h⟩⟩
  rw [h] at hp
  exact hp
end CompleteProjection

section SizeReduction
open PCF PcfProject
universe w₁₃
variable {I R : Type w₁₃} {a : I → Cardinal.{w₁₃}} {τ : Cardinal.{w₁₃}}

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : IsGreatest {ν | Possible a ν} τ)
    (S : R → Set I) (hc : ∀ i, ∃ r, i ∈ S r) (hex : ∀ r, ¬ OnSupport a (S r) τ) :
    ∃ (Y : Type w₁₃) (d : Y → Cardinal.{w₁₃}), #Y ≤ #R ∧ Function.Injective d ∧
      (∀ y, ∃ r, OnSupport a (S r) (d y)) ∧ IsGreatest {ν | Possible d ν} τ := by
  obtain ⟨Y,d,hy,hd,hrep,_,hmax⟩ := complete_size_reduction hr hp isRegular_aleph0
    ((completePossible_aleph0_iff hr).mpr ht.1) (fun _ h => ht.2 h) S hc
    (fun r h => hex r ((completeOn_aleph0_iff hr).mp h))
  refine ⟨Y,d,hy,hd,?_,hmax⟩
  intro y
  obtain ⟨r,h⟩ := hrep y
  exact ⟨r,(completeOn_aleph0_iff hr).mp h⟩
end SizeReduction

section GammaReduction
open PCF PcfProject
universe w₁₄
variable {μ θ σ τ : Cardinal.{w₁₄}}

example (hm : μ.IsSingular) (hθ : θ < μ) (hs : σ.IsRegular)
    (hc : EventuallyGammaClosed μ (Order.succ θ) σ) (h : GammaRep μ θ σ τ) :
    GammaRep μ μ.ord.cof σ τ := by
  apply (gammaRepresentable_succ_iff hm hm.cof_ord_lt).mp
  exact (h.representable hm (Order.lt_succ θ) hθ).reduce_closed
    (hm.isSuccLimit.succ_lt hθ) (isRegular_succ
      ((hs.aleph0_le.trans h.cof_bounds.1).trans h.cof_bounds.2)) hs hc
end GammaReduction

section GammaRowsExample
open PCF PcfProject
universe w₁₆
variable {μ θ σ ρ τ : Cardinal.{w₁₆}}

example (h : GammaRepresentable μ θ ρ τ) (hθ : θ < μ)
    (hrθ : θ.IsRegular) (hs : σ.IsRegular) (hle : σ ≤ μ.ord.cof)
    (hc : EventuallyGammaClosed μ θ σ) (hsρ : σ ≤ ρ) :
    ∃ (X : Type w₁₆) (b : X → Cardinal.{w₁₆}) (L : Point μ.ord.cof → Set X),
      ∀ U, CompleteOn b (rowUnion L U) ρ τ ↔ μ.ord.cof ≤ #U := by
  obtain ⟨X,b,L,hL⟩ := h.organized hθ hrθ hs hle hc
  refine ⟨X,b,L,fun U => ⟨?_,hL.full U⟩⟩
  rintro ⟨ht,J,hj,hJ,he,hc'⟩
  by_contra! hlt
  exact h.2.1.not_ge (hL.small h.1 hle U hlt τ
    ⟨ht,J,hj,fun _ hT => hJ (hT.trans_le hsρ),he,hc'⟩).le
end GammaRowsExample

section GammaUpgradeExample
open PCF PcfProject
universe w₁₇
variable {μ θ σ ρ υ τ : Cardinal.{w₁₇}}

example (h : GammaRepresentable μ θ ρ τ) (hθ : θ < μ) (hrθ : θ.IsRegular)
    (hc : EventuallyGammaClosed μ θ σ) (hs : σ.IsRegular)
    (hle : σ ≤ ρ) (hr : ρ.IsRegular) (hrυ : ρ ≤ υ) (hu : υ.IsRegular)
    (hb : ∀ η, ρ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    GammaRep μ μ.ord.cof υ τ :=
  (gammaRepresentable_succ_iff h.1 h.1.cof_ord_lt).mp
    ((hc.upgrade_iff hθ hrθ h.cof_bounds.2 hs hle hr hrυ hu hb).mp h)
end GammaUpgradeExample

section GammaUnionExample
open PCF PcfProject
universe w₁₈
variable {μ θ σ τ : Cardinal.{w₁₈}}

example (h : GammaRepresentable μ θ σ τ) (hθ : θ < μ) (hr : θ.IsRegular)
    (hs : σ.IsRegular) (hlo : σ < μ.ord.cof)
    (hsmall : ¬GammaRep μ μ.ord.cof σ τ) :
    GammaRepresentable μ θ (Order.succ σ) τ := by
  have hg := (gamma_union_finite h.1 hθ hr hs 1 (Order.lt_succ σ).le le_rfl
    (Order.succ_le_iff.mpr hlo) h.cof_bounds.2).mp h
  exact hg.resolve_left fun ht => hsmall ((gammaRepresentable_succ_iff h.1 h.1.cof_ord_lt).mp ht)
end GammaUnionExample

section StrictCoverSpectrumExample
open PCF
universe w₁₉
variable {X : Type w₁₉} {θ κ σ : Cardinal.{w₁₉}}

example (ht : θ < κ) (hk : ℵ₀ ≤ κ) (h1 : 1 < θ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hn : ∀ ν, κ ≤ ν → ν ≤ #X → ν.IsSingular → σ ≤ ν.ord.cof → θ ≤ ν.ord.cof) :
    strictCov X κ θ σ = #X := by
  have h := strictCov_le_iff_interval ht hk h1 hl hs hu
    (M := strictCov X κ θ σ)
  exact le_antisymm ((strictCov_le_iff_interval ht hk h1 hl hs hu).mpr
    ⟨le_rfl,fun ν hν hX hs' hlo hhi => False.elim ((hn ν hν hX hs' hlo).not_gt hhi)⟩)
    (h.mp le_rfl).1
end StrictCoverSpectrumExample

section GammaFiniteRangeExample
open PCF
universe w₂₀
variable {μ : Cardinal.{w₂₀}}

example (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    {M | ∃ θ, μ.ord.cof ≤ θ ∧ θ < μ ∧ M = ppAt μ θ}.Finite := by
  refine (ppGammaStrict_finite hm hu isRegular_aleph0 hu.le).subset ?_
  rintro _ ⟨θ,hlo,ht,rfl⟩
  exact ⟨_,isRegular_succ (hu.le.trans hlo),hlo.trans_lt (Order.lt_succ _),
    hm.isSuccLimit.succ_lt ht,(ppGammaStrict_aleph0 hm ht).symm⟩
end GammaFiniteRangeExample

section StrictCoverFiniteExample
open PCF
universe w₂₁
variable {κ μ : Cardinal.{w₂₁}}

example (h : κ < μ) (θ : ℕ → Cardinal.{w₂₁}) (ht : ∀ i, θ i < κ) :
    ¬StrictMono (fun i => strictCov (Point μ) κ (θ i) (ℵ_ 1)) := by
  intro hm
  exact infinite_range_of_injective hm.injective
    ((gitik_shelah_cover_finite h).subset (by
      rintro _ ⟨i,rfl⟩
      exact ⟨θ i,ht i,rfl⟩))
end StrictCoverFiniteExample

section SingularScalesExample
open PCF
universe w₂₂
variable {μ τ : Cardinal.{w₂₂}}

example (hm : μ.IsSingular) (ht : τ.IsRegular) (hl : μ.ord.cof < τ) (hu : τ ≤ μ)
    (h : OrderedTransfer (Point (Order.succ μ)) (Point μ.ord.cof) μ τ) : ¬ WeakSquare μ := by
  obtain ⟨_,_,ha,F,hf,_⟩ := singular_bad_of_transfer hm ht hl hu h
  exact F.bad_not_weakSquare ha hm.aleph0_le hf

example (hm : μ.IsSingular) (hs : JensenSquare μ) :
    ∃ a : Point μ.ord.cof → Cardinal.{w₂₂}, StrictMono a ∧ Factors a μ ∧
      ∃ F : TailScale a (Point (Order.succ μ)), ¬Stationary {δ | BadAt F.seq δ} := by
  obtain ⟨a,h,ha,F,hf⟩ := singular_veryGood_of_square hm hs
  exact ⟨a,h,ha,F,fun ht => (bad_iff_stationary _).mpr ht hf.good⟩
end SingularScalesExample

section BoundedRepresentationExample
open PCF PcfProject
universe w₂₃
variable {μ θ τ : Cardinal.{w₂₃}}

example (h : Represented μ θ τ) (hm : μ.IsSingular)
    (hω : ℵ₀ < μ.ord.cof) (hle : μ.ord.cof ≤ θ) (hθ : θ < μ)
    (hc : ∃ ξ < μ, ∀ ν, ξ < ν → ν < μ → ν.IsSingular → ν.ord.cof ≤ θ → ppAt ν θ < μ) :
    ∃ c : Point μ.ord.cof → Cardinal.{w₂₃}, StrictMono c ∧ Factors c μ ∧
      HasTrueCofinality (frame c (boundedTags c (aleph0_pos.trans_le hm.aleph0_le)))
        (PCF.length τ) := by
  obtain ⟨c,H⟩ := h.by_bounded hm hω hle hθ hc
  letI := point_nonempty (isRegular_cof (isSuccLimit_ord hm.aleph0_le))
  refine ⟨c,H.increasing,H.factors,?_⟩
  rw [H.factors.boundedTags_eq_tail H.increasing.monotone]
  exact (tailScale_iff_tcf H.factors.regular h.1).mp H.scale
end BoundedRepresentationExample

section LocalExactExample
open PCF PcfProject
universe w₂₄
variable {I X : Type w₂₄} [LinearOrder I] [Nonempty I] [LinearOrder X] [WellFoundedLT X]
  {a : I → Cardinal.{w₂₄}}

example (F : TailScale a X) (β : X) [Nonempty (Iio β)] [NoMaxOrder (Iio β)]
    (hi : #I < Order.cof (Iio β)) :
    GoodAt F.seq β ↔ ∃ g, OrdinalProduct.ExactUpper (SetIdeal.ofFilter Filter.atTop)
      (ordinalRows (fun x : Iio β => F.seq x.val)) g ∧ ∀ i, (g i).cof = Order.cof (Iio β) :=
  good_iff_uniform_exact (F := fun x : Iio β => F.seq x.val)
    (fun {_ _} h => F.increasing h) hi
end LocalExactExample

section ExactGluingExample
open PCF PCF.OrdinalProduct Invariants

example {θ : Cardinal.{0}} (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (hb : θ < boundingNumber ∨ dominatingNumber < θ)
    (A : ℕ → Set ℕ) (ha : ∀ n, (A n).Infinite)
    (r : Point θ → ℕ → Ordinal.{0})
    (h : OrdinalProduct.Increasing (onSet (⋃ n, A n)) r)
    (he : ∀ n, ∃ g, UniformExact (A n) r g θ) :
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ ⋃ n, A n ∧ (∀ n, (A n \ B).Finite) ∧
      ∃ g, UniformExact B r g θ := by
  obtain ⟨B,hB,hA,hg⟩ := glue_exact hr hω hb h he
  refine ⟨B,fun hm => ha 0 ?_,hB,hA,hg⟩
  exact ((hA 0).union hm).subset fun i hi => by
    by_cases h : i ∈ B
    · exact Or.inr h
    exact Or.inl ⟨hi,h⟩
end ExactGluingExample

section ScaleReflectionExample
open PCF
universe w₂₆
variable {κ : Cardinal.{w₂₆}} {a : Point κ.ord.cof → Cardinal.{w₂₆}}
  {T : Set (Point (Order.succ κ))}

example (hk : κ.IsSingular) (ha : Factors a κ) (F : TailScale a (Point (Order.succ κ)))
    (hv : EverywhereVeryGood F.seq) (ht : Stationary T)
    (hs : Simultaneous (Point κ.ord.cof) T (Order.succ κ.ord.cof)) : False :=
  F.not_simultaneous hk ha hv.veryGood ht hs
end ScaleReflectionExample

section NarrowSquareExample
open PCF
universe w₂₇
variable {κ μ : Cardinal.{w₂₇}} {T : Set (Point (Order.succ κ))}

example (hk : κ.IsSingular) (hm : μ < κ) (hs : SquareAtMost κ μ)
    (ht : Stationary T) :
    ∃ S : Point κ.ord.cof → Set (Point (Order.succ κ)),
      (∀ i, S i ⊆ T ∧ Stationary (S i)) ∧
      ∀ δ, κ.ord.cof < Order.cof (Iio δ) → #{i | ReflectsAt (S i) δ} < κ.ord.cof := by
  obtain ⟨_,_,ha,F,hv⟩ := singular_everywhereVeryGood_of_square hk hm hs
  exact F.few_reflections hk ha hv.veryGood ht
end NarrowSquareExample

section ContinuousVeryGoodExample
open PCF
universe w₂₈
variable {I X : Type w₂₈} [LinearOrder I] [Nonempty I] [LinearOrder X]
  [WellFoundedLT X] [NoMaxOrder X] {a : I → Cardinal.{w₂₈}}

example (F : TailScale a X) (hi : ℵ₀ ≤ #I) (h : EverywhereVeryGood F.seq) :
    ∃ G : TailScale a X, EverywhereVeryGood G.seq ∧ ∀ δ, #I < Order.cof (Iio δ) →
      ExactAt G.seq δ ∧ ∃ i, ∀ j ≥ i, (ordinalRows G.seq δ j).cof = Order.cof (Iio δ) := by
  obtain ⟨G,_,hg,he⟩ := F.tighten hi h
  exact ⟨G,hg,fun δ hd => ⟨he δ hd,
    (he δ hd).tail_cof G.increasing hi hd (hg δ hd).good⟩⟩
end ContinuousVeryGoodExample

section EscapingRowsExample
open PCF PCF.OrdinalProduct Invariants

example {A : ℕ → Set ℕ} (ha : Monotone A) (hd : ∀ n, (A (n+1) \ A n).Infinite) :
    ∃ f : PCF.Point boundingNumber → ℕ → Ordinal.{0}, OrdinalProduct.Increasing (onSet univ) f ∧
      (∀ n, ∃ g, UniformExact (A n) f g boundingNumber) ∧
      ∀ σ, ¬ ∃ g, ExactUpper (onSet (diagonalSet A σ)) f g := by
  obtain ⟨f,hf,he,hn⟩ := escaping_rows ha hd
  exact ⟨f,hf,fun n => ⟨_,he n⟩,fun σ => (hn _ (diagonalSet_covers A σ)).2⟩

end EscapingRowsExample

section EscapingLaddersExample
open PCF PCF.OrdinalProduct Invariants

example {A : ℕ → Set ℕ} (ha : Monotone A)
    (hd : ∀ n, (A (n+1) \ A n).Infinite) (h : dominatingNumber = ℵ₁) :
    ∃ f : PCF.Point ℵ₁ → ℕ → Ordinal.{0}, OrdinalProduct.Increasing (onSet univ) f ∧
      (∃ g, Upper (onSet univ) f g ∧ ∀ n, UniformExact (A n) f g ℵ₁) ∧
      ∀ σ, ¬ ∃ g, ExactUpper (onSet (diagonalSet A σ)) f g := by
  obtain ⟨f,hf,hu,he,hn⟩ := escaping_ladders ha hd h
  exact ⟨f,hf,⟨_,hu,he⟩,fun σ => (hn _ (diagonalSet_covers A σ)).2⟩

end EscapingLaddersExample

section StationaryExactExample
open PCF PCF.OrdinalProduct

example {I : Type*} {J : PcfProject.Ideal I} {ζ : Ordinal} {θ : Cardinal}
    {f : ζ.ToType → I → Ordinal}
    (hf : OrdinalProduct.Increasing J f) (ht : θ.IsRegular) (hi : #I < θ) (hx : θ < ζ.cof) :
    PcfProject.Stationary (UniformPoints J f θ) ↔
      ∃ g, ExactUpper J f g ∧ ∀ i, θ ≤ (g i).cof :=
  stationary_uniform_iff hf ht hi (hx.trans_eq (Ordinal.cof_toType _).symm)

end StationaryExactExample

section StrongStarExample
open PCF PCF.OrdinalProduct
universe w

example {I : Type w} {J : PcfProject.Ideal I} {θ κ : Cardinal.{w}}
    {f : PCF.Point κ → I → Ordinal.{w}} (hf : OrdinalProduct.Increasing J f)
    (ht : θ.IsRegular) (hl : κ.IsRegular) (hi : #I < θ) (h : θ ≤ κ)
    (hg : Order.succ #I < κ) :
    (Star J f θ ↔ BoundingProjection J f θ) ∧
    (BoundingProjection J f θ ↔ ∃ g, ExactUpper J f g ∧ J.Eventually fun i => θ ≤ (g i).cof) := by
  have hc : Order.cof (PCF.Point κ) = κ := (Ordinal.cof_toType _).trans hl.cof_ord
  exact star_iff_bounding_projection hf ht hi (h.trans_eq hc.symm) (hg.trans_eq hc.symm)

end StrongStarExample

section SmoothLabelsExample
open PCF
universe w

example {I X : Type w} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hx : ∀ i, #X < a i)
    (hb : ∀ x, Possible a (b x)) :
    ∃ B, SmoothOn a b B ∧ ∀ s : Set I,
      SmoothOn (fun i : s => a i.val) b (fun x => Subtype.val ⁻¹' B x) := by
  obtain ⟨B,h,_⟩ := smooth_generators_for hr hp hx hb
  exact ⟨B,h,fun s => h.reindex Subtype.val id hr
    (fun i => (mk_set_le s).trans_lt (hp i.val))⟩

end SmoothLabelsExample

section SmoothTailExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (h : ∀ i, 2 ^ #I ≤ a i) :
    ∃ B : {τ // Possible a τ} → Set I,
      (∀ x, Generates a x.val (B x)) ∧
      (∀ x y i, i ∈ B x → a i = y.val → B y ⊆ B x) := by
  have hl : (range a ∩ Iic (2 ^ #I)).Finite := by
    apply (Set.finite_singleton (2 ^ #I)).subset
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact mem_singleton_iff.mpr (le_antisymm hi (h i))
  obtain ⟨B,hg,ht,_⟩ := smooth_full_spectrum hr hp hl
  exact ⟨B,hg,ht⟩

end SmoothTailExample

section ClosedSmoothExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) :
    ∃ B : I → Set I, (∀ j, Generates a (a j) (B j)) ∧
      ∀ i j, OnSupport a (B j) (a i) ↔ B i ⊆ B j := by
  obtain ⟨B,hb,hc⟩ := closed_smooth_generators hr hp
  refine ⟨B,hb.generates,fun i j => ?_⟩
  change i ∈ pcfClosure a (B j) ↔ _
  rw [hc]
  exact hb.mem_iff hr hp

end ClosedSmoothExample

section SpectrumIntersectionExample
open PCF
universe w z

example {I : Type w} {a : I → Cardinal.{w}} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hl : (range a ∩ Iic (2 ^ #I)).Finite) :
    ∃ C : {ν // Possible a ν} → Set I, (∀ x, pcfClosure a (C x) = C x) ∧
      ∀ (X : Type z) (f : X → {ν // Possible a ν}) (τ σ : Cardinal.{w}) (S : Set I),
        CompleteOn a (S ∩ ⋂ t, C (f t)) σ τ ↔
          CompleteOn a S σ τ ∧ ∀ t, OnSupport a (C (f t)) τ := by
  obtain ⟨C,h⟩ := spectral_full hr hp hl
  refine ⟨C,h.closed,fun X f τ σ S => ?_⟩
  by_cases ht : Possible a τ
  · exact h.complete_inter hr hp ⟨τ,ht⟩ f S σ
  exact ⟨fun hc => (ht (hc.completePossible.possible hr)).elim,
    fun hc => (ht (hc.1.completePossible.possible hr)).elim⟩

end SpectrumIntersectionExample

section GeneratorCompactnessExample
open PCF
universe w

example {I X Y : Type w} [LinearOrder Y] {a : I → Cardinal.{w}}
    {b : X → Cardinal.{w}} {B : X → Set I} {σ : Cardinal.{w}}
    (h : SpectralSystem a b B) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hk : ∀ ν, CompletePossible a σ ν → ν ∈ range b)
    (hy : σ ≤ Order.cof Y) (f : Y → X) (ha : Antitone (fun y => B (f y))) :
    ∃ y, ∀ z ≥ y, B (f z) = ⋂ t, B (f t) :=
  generatorUnion_stabilizes h hr hp hs hk hy (fun y => generatorUnion_single hs B (f y)) ha

end GeneratorCompactnessExample

section SingularArithmeticExample
open PCF
universe w

example {X : Type w} (h : ShelahStrong.{w}) {κ σ : Cardinal.{w}}
    (hu : ℵ₀ < σ) (hs : σ.IsRegular) (hl : σ ≤ κ) (ht : κ < #X)
    (hlo : σ ≤ (#X).ord.cof) (hhi : (#X).ord.cof ≤ κ) :
    covSize X κ κ σ = Order.succ #X := by
  rw [h.cov_size (hu.le.trans hl) le_rfl ((one_lt_aleph0.trans hu).le.trans hl) ht hs hu,
    if_pos ⟨hlo,hhi⟩]

end SingularArithmeticExample

section StrongSpectrumExample
open PCF
universe w

example (h : ShelahStrong.{w}) {I : Type w} {a : I → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {σ μ : Cardinal.{w}} (hl : FactorLimit a μ) (hu : ∀ i, a i < μ) (hs : ℵ₀ ≤ σ) :
    CompletePossible a σ (Order.succ μ) ↔ σ ≤ μ.ord.cof := by
  rw [h.complete_possible_iff hr hp hs]
  refine ⟨?_,fun he => Or.inr ⟨μ,hl,he,rfl⟩⟩
  rintro (⟨i,hi⟩ | ⟨ν,_,he,eq⟩)
  · exact ((hu i).not_ge ((Order.le_succ _).trans_eq hi.symm)).elim
  obtain rfl : μ = ν := Order.succ_injective eq
  exact he

end StrongSpectrumExample

section StrongGeneratorsExample
open PCF
universe w
variable {I : Type w} {a : I → Cardinal.{w}}
  (h : ShelahStrong.{w}) (hr : ∀ i, (a i).IsRegular)
  (hp : ∀ i, Cardinal.mk I < a i)
include h hr hp

example :
    SpectralSystem a (fun t : {ν // Possible a ν} => t.val)
      (fun t => {i | a i ≤ t.val}) :=
  h.initial_system hr hp (fun t => t.property.1)

example (σ : Cardinal.{w}) :
    Cardinal.mk {ν // CompletePossible a σ ν} = Cardinal.mk (Set.range a) :=
  h.complete_card hr hp σ
end StrongGeneratorsExample

section CharacteristicCoverExample
open PCF Cardinal
universe w
variable {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {δ : Cardinal.{w}}

example (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ V : Set (Section a), AmpleCuts a δ V ∧
      ∀ W : Set (Section a), AmpleCuts a δ W → #V ≤ #W := by
  obtain ⟨V,hv,h⟩ := characteristic_cover hr hd hu hi ha
  exact ⟨V,h,fun W hw => hv.trans_le (Order.cof_le (hw.cofinal hd))⟩
end CharacteristicCoverExample

section AdaptiveCutsExample
open PCF
universe w
variable {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {δ M : Cardinal.{w}}

example (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (ha : ∀ i, δ < a i) (hm : ℵ₀ ≤ M)
    (hb : ∀ (S : Set I), #S < δ → ∀ ν, OnSupport a S ν → ν ≤ M)
    (seed : ∀ t : Point δ, (Iio t → Section a) → Set I)
    (hs : ∀ t h, #(seed t h) < δ) :
    ∃ V : Set (Section a), #V ≤ M ∧ ∃ (r : Point δ → Section a) (c : Section a),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      ∀ t, ∃ v ∈ V, ∀ i ∈ seed t (fun z => r z.val), v i = c i := by
  obtain ⟨V,hV,h⟩ := (adaptive_cuts_iff hr hp hd hu ha hm).mpr hb
  obtain ⟨r,c,hc,_,hv⟩ := h seed hs fun _ _ v => v
  exact ⟨V,hV,r,c,hc,hv⟩

end AdaptiveCutsExample

section AdaptiveHullsExample
open PCF
universe w
variable {X I : Type w} {κ : Cardinal.{w}} {a : I → Cardinal.{w}}

example (hk : κ.IsRegular) (hm : (#X).IsSingular) (hx : κ < #X)
    (hi : #I ≤ κ)
    (h : ∀ ν, ν ∈ range a ↔ ν.IsRegular ∧ Order.succ (Order.succ κ) ≤ ν ∧ ν < #X) :
    IsLUB {ν | ∃ S : Set I, #S = (#X).ord.cof ∧ OnSupport a S ν}
      (covSize X κ (#X).ord.cof 2) := by
  have ha (i : I) := (h _).mp (mem_range_self (f := a) i)
  refine small_support_cover_cof hm (hm.isSuccLimit.succ_lt hx) (fun i => (ha i).1) hi
    (fun i => (Order.lt_succ κ).trans_le
      ((Order.lt_succ _).le.trans (ha i).2.1)) (fun i => (ha i).2.2) ?_
  intro ν hν hl
  exact (h _).mpr ⟨isRegular_succ (hk.aleph0_le.trans
    ((Order.lt_succ _).le.trans hν)),Order.succ_le_succ hν,hm.isSuccLimit.succ_lt hl⟩

end AdaptiveHullsExample

section AlephCoverExample
open PCF
universe w
variable {α : Ordinal.{w}}

example (hs : Order.IsSuccLimit α) (hα : α.card < ℵ_ α) :
    strictCov (Point (ℵ_ α)) (Order.succ α.card) (Order.succ α.cof) 2 <
      ℵ_ (Order.succ (α.card ^ α.cof)).ord := by
  rw [strictCov_succ]
  exact (aleph_cof_index hs hα).1

end AlephCoverExample

section BlockCalculusExample
open PCF
universe w
variable {X : Type w} {κ θ σ M : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hs : σ ≤ Order.succ κ)
    (h : CoverBound X κ θ σ M) (hc : CoverBound (Point M) κ κ 2 M) :
    CoverBound X κ θ 2 M :=
  h.bundle hk hs hc

end BlockCalculusExample

section FixedReductionExample
open PCF
universe w
variable {X : Type w} {κ : Cardinal.{w}}

example (h : ShelahStrong.{w}) (hk : ℵ₀ ≤ κ) (hx : κ < #X)
    (hb : (#X).ord < Ordinal.nfp (fun α => (ℵ_ α).ord) 0) :
    covSize X κ κ 2 = if (#X).ord.cof ≤ κ then Order.succ #X else #X := by
  rw [← fixedSets_cof hk hx.le]
  exact h.below_first_fixed hk hx hb

end FixedReductionExample

section ApproachLaddersExample
open PCF
universe w
variable {χ σ τ κ : Cardinal.{w}}

example (hc : χ.IsRegular) (hs : σ.IsRegular) (ht : τ.IsRegular) (hk : κ.IsRegular)
    (hcs : χ < σ) (hst : σ < τ) (htk : τ < κ) :
    ∃ p : Point κ × Point τ → Point χ → Point κ, (∀ j, StrictMono (p j)) ∧
      ∀ F : Set (Point κ) → Point κ, ∃ j,
        ∀ s t, s < t → F (p j '' Iio s) < p j t := by
  obtain ⟨p,hp,h⟩ := history_ladders hc hs ht hk hcs hst htk
  exact ⟨p,hp,fun F => h (fun A _ => F A)⟩

end ApproachLaddersExample

section ApproachableStationaryExample
open PCF
universe w
variable {μ χ : Cardinal.{w}} {I : Type w} [LinearOrder I] {a : I → Cardinal.{w}}

example (hm : μ.IsSingular) (hc : χ.IsRegular) (hχ : χ < μ) (ha : Factors a μ)
    (hi : #I < χ) (F : TailScale a (Point (Order.succ μ))) :
    Stationary {z | Order.cof (Iio z) = χ ∧ ¬ BadAt F.seq z} :=
  (F.stationary_good hm hc hχ ha hi).mono fun _ h => ⟨h.1,fun hb => hb.2 h.2⟩

end ApproachableStationaryExample

section CoherentSegmentsExample
open PCF
universe w
variable {μ : Cardinal.{w}}

example (hm : μ.IsRegular) (hu : ℵ₀ < μ) :
    ∃ B : Point (Order.succ μ) → Point μ → Set (Point (Order.succ μ)),
      ∀ z, Order.cof (Iio z) < μ → ∃ i, #(B z i) < μ ∧
        (∀ x < z, ∃ y ∈ B z i, x ≤ y) ∧ ∀ y ∈ B z i, B y i = B z i ∩ Iio y := by
  letI := point_nonempty hm
  obtain ⟨B,hB,_,h⟩ := coherent_segments hm hu
  refine ⟨B,fun z hz => ?_⟩
  obtain ⟨C,hC,hi⟩ := h z hz
  obtain ⟨i,hi'⟩ := PcfProject.isClub_nonempty hC
  exact ⟨i,(hB z i).2,hi i hi'⟩

end CoherentSegmentsExample

section ApproachRegularExample
open PCF
universe w
variable {χ : Cardinal.{w}}

example (hc : χ.IsRegular) :
    ∃ A : Point (Order.succ (Order.succ χ)) → Set (Point (Order.succ (Order.succ χ))),
      (∀ x, #(A x) < χ) ∧ Stationary {z | Order.cof (Iio z) = χ ∧ Approachable A z} :=
  stationary_approachable hc (isRegular_succ (isRegular_succ hc.aleph0_le).aleph0_le)
    (Order.lt_succ _)

end ApproachRegularExample

section ApproachIdealExample
open PCF
universe w
variable {χ κ : Cardinal.{w}}

example (hc : χ.IsRegular) (hk : κ.IsRegular) (hl : Order.succ χ < κ) :
    ∃ S : Set (Point κ), Stationary S ∧
      ∃ P, SmallLevels P ∧ ∀ z ∈ S, Order.IsSuccLimit z →
        χ.ord < Ordinal.type (α := Iio z) (· < ·) → ShortApproach P z := by
  obtain ⟨S,hS,⟨_,P,hP,h⟩,he⟩ := stationary_shelahSmall hc hk hl
  exact ⟨S,hS,P,hP,fun z hz hlim hlt => h z hz hlim (by rw [he z hz]; exact hlt)⟩

end ApproachIdealExample

section RecordPrefixesExample
open PCF
universe w
variable {κ : Cardinal.{w}}

example (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {L : Point κ → Set (Point κ)} (hL : ∀ i, BddAbove (L i)) :
    ∃ R, SuccessorRows R ∧ ∃ D, IsClub D ∧ ∀ z ∈ D, Approachable L z →
      ∀ y < z, ∃ x ∈ R z, y < x ∧ R x = R z ∩ Iio x := by
  obtain ⟨R,hr,D,hd,h⟩ := successorRows_of_list hk hu hL
  refine ⟨R,hr,D,hd,fun z hz ha y hy => ?_⟩
  obtain ⟨x,hx,hlt,_⟩ := (h z hz ha).1.2 y hy
  exact ⟨x,hx,hlt,(hr.2 z x hx).2⟩

end RecordPrefixesExample

section CoherentApproachExample
open PCF
universe w
variable {χ κ : Cardinal.{w}}

example (hc : χ.IsRegular) (hk : κ.IsRegular) (hl : Order.succ χ < κ) :
    ∃ C : Point κ → Set (Point κ), IsApproachSystem C ∧
      Stationary {z | Order.cof (Iio z) = χ ∧ ClubBelow (C z) z ∧
        Ordinal.type (α := C z) (· < ·) = χ.ord} := by
  obtain ⟨S,hS,hs,he⟩ := stationary_shelahSmall hc hk hl
  have hu := hc.aleph0_le.trans_lt ((Order.le_succ χ).trans_lt hl)
  obtain ⟨C,hc',D,hd,h⟩ := (shelahSmall_iff_system hk hu S).mp hs
  refine ⟨C,hc',fun E hE => ?_⟩
  have hn := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  obtain ⟨z,hz,hD,hzE⟩ := hS _ (hd.inter hn hE)
  obtain ⟨_,hlim,hord⟩ := h z hz hD
  exact ⟨z,⟨he z hz,⟨(hc' z).1,hlim,(hc' z).2.1⟩,
    hord.trans (congrArg Cardinal.ord (he z hz))⟩,hzE⟩

end CoherentApproachExample

section NormalApproachExample
open PCF
universe w
variable {μ : Cardinal.{w}} {I : Type w} [LinearOrder I] {a : I → Cardinal.{w}}

example (F : TailScale a (Point (Order.succ μ))) (hm : ℵ₀ ≤ μ) (ha : Factors a μ)
    (hb : BadScale F.seq) {Y : Type w} (c : Point (Order.succ μ) → Y) (hy : #Y ≤ μ) :
    ∃ y, ¬ ShelahSmall {z | BadAt F.seq z ∧ c z = y} := by
  exact SetIdeal.positive_fiber _
    (shelah_complete (isRegular_succ hm) (hm.trans_lt (Order.lt_succ μ)))
    ((F.badScale_iff_positive hm ha).mp hb) c (Order.lt_succ_iff.mpr hy)

end NormalApproachExample

section RevisedDensityExample
open PCF
universe w

example {X : Type w} {μ : Cardinal.{w}} (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ)
    (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ σ.IsRegular ∧
      ∃ P : Set (Set X), #P = #X ∧ DenseSubsets P σ :=
  regular_density hm hu hl

end RevisedDensityExample

section BoundedGuessesExample
open PCF
universe w

example {L : Cardinal.{w}} (h : ℵ₀ ≤ L) (hg : 2 ^ L = Order.succ L)
    (A : Set (Point (Order.succ L))) :
    ∃ b : CutBook (Point (Order.succ L)), ∃ C : Set (Point (Order.succ L)), IsClub C ∧
      ∀ x ∈ C, ∀ y < x, b.tag y A < x ∧ b.tag y C < x := by
  letI := Cardinal.noMaxOrder (h.trans (Order.le_succ _))
  obtain ⟨b⟩ := cutBook_of_gch h hg
  have hr := isRegular_succ h
  obtain ⟨C,hC,_,he⟩ := b.closed_club
    (PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hr
      (h.trans_lt (Order.lt_succ L)))
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular hr) IsClub.univ A
  exact ⟨b,C,hC,he⟩

end BoundedGuessesExample

section RevisedDiamondExample
open PCF Ordinal
universe w

example {L : Cardinal.{w}} (hl : ℶ_ ω ≤ L) :
    DiamondOn (univ : Set (Point (Order.succ L))) ↔ 2 ^ L = Order.succ L :=
  diamond_iff_gch_above_beth_omega hl

example {L μ : Cardinal.{w}} (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ)
    (hl : μ ≤ L) (hg : 2 ^ L = Order.succ L) :
    ∃ σ < μ, ℵ₀ < σ ∧ DiamondPlusOn
      {x : Point (Order.succ L) | σ ≤ Order.cof (Iio x) ∧ Order.cof (Iio x) < μ} :=
  revised_diamond_plus hm hu hl hg

end RevisedDiamondExample

section ExtensionColoursExample
open PCF
universe w

example {μ θ : Cardinal.{w}} (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ) :
    ∃ w : Point μ → Point (2 ^ μ) → Point μ,
      ∀ A : Set (Point (2 ^ μ)), #A ≤ θ → ∀ f : A → Point μ,
        ∃ i, ∀ a : A, w i a = f a :=
  engelking_karlowicz hm he (mk_ord_toType _).le

end ExtensionColoursExample

section RankedLinksExample
open PCF Forcing
universe w

example {X I : Type w} [Preorder X] [LinearOrder I] [WellFoundedLT I]
    {μ θ : Cardinal.{w}} (ht : ℵ₀ ≤ θ) (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ) (hi : #I ≤ 2 ^ μ)
    (r : X → I) (hp : ∀ x y, ∃ P : Set X, #P ≤ θ ∧ Screen r x (r y) P)
    (hl : ∀ x y, Compatible x y → ∃ z, z ≤ x ∧ z ≤ y ∧ r z ≤ max (r x) (r y))
    (p : X → Point μ) (hc : ∀ x y, r x = r y → p x = p y → Compatible x y) :
    ∃ c : X → Point μ, ∀ x y, c x = c y → Compatible x y :=
  ranked_links ht hm he hi hp hl p hc

end RankedLinksExample

section TraceBasesExample
open PCF Forcing
universe w

example {I B : Type w} [LinearOrder I] [CompleteBooleanAlgebra B] {σ : Cardinal.{w}}
    (hu : ℵ₀ < σ) (hcc : ChainCondition ℵ₁ B) (F : I → Set B)
    (hm : Monotone F) (h : ∀ i, MeetRich (F i) σ) :
    TraceBasis (⋃ i, F i) (2 ^ σ) :=
  trace_of_chain hm h
    (fun A ha hd => (hcc A ha hd).trans_le (aleph_one_le_iff.mpr hu))
    hu.le (cantor σ).le (fun _ h => power_le_power_left (by simp) h.le)

end TraceBasesExample

section UniformDensityExample
open PCF
universe w

example {μ L : Cardinal.{w}} (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ)
    (hl : μ < L.ord.cof) :
    ∃ σ < μ, ℵ₀ < σ ∧ σ.IsRegular ∧ ∀ X : Type w, #X < L →
      ∃ P : Set (Set X), #P < L ∧ DenseSubsets P σ :=
  density_below hm hu hl

end UniformDensityExample

section DensityTailExample
open PCF
universe w

example {μ L : Cardinal.{w}} (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ < μ, σ ≤ κ.ord.cof → ∀ X : Type w, #X < L →
      ∃ P : Set (Set X), #P < L ∧ DenseSubsets P κ :=
  density_tail hm hu hl

end DensityTailExample

section BooleanLayersExample
open PCF Forcing
universe w

example {B I : Type w} [CompleteBooleanAlgebra B] [LinearOrder I] [WellFoundedLT I]
    {σ μ : Cardinal.{w}} (hs : ℵ₀ ≤ σ) (hm : ℵ₀ ≤ μ) (he : μ ^ ((2 : Cardinal.{w}) ^ σ) = μ)
    (hi : #I ≤ 2 ^ μ) (hcc : ChainCondition σ B) (F : I → Set B)
    (hF : Monotone F) (hf : ∀ i, BoolStage (F i)) (hc : ∀ i, LinkedOn (F i) μ)
    (hd : ∀ i, MeetRich (F i) σ) : LinkedOn (⋃ i, F i) μ :=
  linked_rich_layers hs hm he (cantor σ).le
    (fun _ h => power_le_power_left (by simp) h.le) hi hcc hF hf hc hd

end BooleanLayersExample

section CCCLinkedExample
open PCF Forcing
open scoped Ordinal
universe w

example {B : Type w} [BooleanAlgebra B] {μ : Cardinal.{w}}
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → A.Countable)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ :=
  ccc_linked hcc hm hp hb

end CCCLinkedExample

section RevisedKnasterExample
open PCF Forcing
open scoped Ordinal
universe w

example {V I : Type w} {Q : I → Type w} [∀ i, Preorder (Q i)] {μ : Cardinal.{w}}
    (hcc : ∀ i, CCC (Q i)) (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ)
    (hi : #I < ℶ_ ω) (hv : μ < (#V).ord.cof) (hb : #V ≤ 2 ^ μ) (f : V → ∀ i, Q i) :
    ∃ T : Set V, #T = #V ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ i, Compatible (f x i) (f y i) :=
  revised_knaster_family hcc
    (isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit)
    (beth_zero.symm.trans_lt (beth_strictMono Ordinal.omega0_pos)) hm hp hi hv hb f

end RevisedKnasterExample

section ChainKnasterExample
open PCF
universe w

example {B : Type w} [BooleanAlgebra B] {κ μ : Cardinal.{w}}
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (hp : μ ^ bethOmegaAbove κ = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ :=
  (chain_consequences hcc hk hm hp).1 hb

end ChainKnasterExample

section FreeSpectrumExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}
    (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (b : Point (Order.succ κ) → Cardinal.{w}) (hb : ∀ x, Possible a (b x)) :
    ¬ ∀ x, (belowIdeal b (b x)).Small (Iio x) := by
  obtain ⟨x,ν,hν,h⟩ := spectrum_no_long_free hk hi hr hp hb
  exact fun he => hν.not_gt ((below_iff_onSupport (fun y => (hb y).1)).mp (he x) ν h)

end FreeSpectrumExample

section LocalizationExample
open PCF
universe w

example {I X : Type w} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}
    {τ : Cardinal.{w}} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) (h : Possible b τ) :
    ∃ S : Set X, #S ≤ #I ∧ Possible (fun x : S => b x.val) τ := by
  obtain ⟨S,_,hs,ho⟩ := spectrum_localization hr hp hb hx h
  exact ⟨S,hs,(possible_restrict_iff (fun x => (hb x).1) S).mpr ho⟩

end LocalizationExample

section ClubRepresentationExample
open PCF
universe w

example {μ κ : Cardinal.{w}} (hm : μ.IsSingular) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {c : Point κ → Cardinal.{w}} (hp : ∀ i, κ ≤ c i)
    (ha : Factors (fun i => Order.succ (c i)) μ)
    (hc : ∀ j ∈ PcfProject.StrictLimitPoints (univ : Set (Point κ)),
      c j ≤ ⨆ i : Iio j, c i.val) :
    ∃ C : Set (Point κ), IsClub C ∧ ∀ S ⊆ C, ∀ ν,
      OnSupport (fun i => Order.succ (c i)) S ν → ν ≤ Order.succ μ := by
  obtain ⟨C,hC,hmax,_⟩ := club_representation hm hk hu hp ha hc
  exact ⟨C,hC,fun _ hS _ h => hmax.2 ((possible_restrict_iff ha.regular C).mpr (h.mono hS))⟩

end ClubRepresentationExample

section ContinuousResponsesExample
open PCF
universe w

example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    ∃ c : Point μ.ord.cof → Cardinal.{w}, StrictMono c ∧
      (∀ i, μ.ord.cof ≤ c i ∧ c i < μ) ∧
      ∃ C : Set (Point μ.ord.cof), IsClub C ∧
        Nonempty (TailScale (fun i : C => Order.succ (c i.val)) (Point (Order.succ μ))) := by
  obtain ⟨c,hb,hc,hp,_,_,C,hC,_,_,_,hsc⟩ := singular_club_representation hm hu
  exact ⟨c,hc,fun i => ⟨hp i,hb i⟩,C,hC,hsc⟩

end ContinuousResponsesExample

section LadderBoundsExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {κ L : Cardinal.{w}}
    (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hL : Order.IsSuccLimit L) (hl : Order.succ (Order.succ (Order.succ κ)) < L.ord.cof)
    (δ : Cardinal.{w}) (hd : δ < L) :
    ∃ ν, ν.IsRegular ∧ δ < ν ∧ ν < L ∧ ¬ Possible a ν := by
  have h := hl.trans_le (Ordinal.cof_le_card L.ord |>.trans_eq (card_ord L))
  obtain ⟨γ,hg,hg',hnot⟩ := spectrum_successor_gap hk hi hr hp hL hl
    (le_max_left _ δ) (max_lt h hd)
  have hl' := (le_max_left _ δ).trans hg
  have hi' := hk.trans (Order.le_succ _ |>.trans (Order.le_succ _ |>.trans
    (Order.le_succ _ |>.trans hl')))
  exact ⟨_,isRegular_succ hi',Order.lt_succ_of_le ((le_max_right _ _).trans hg),
    hL.succ_lt hg',hnot⟩

end LadderBoundsExample

section RegularIntervalExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {μ ν τ σ : Cardinal.{w}}
    (ha : RegularInterval a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : CompletePossible a σ μ) (ht : CompletePossible a σ τ)
    (hn : ν.IsRegular) (hl : μ ≤ ν) (hu : ν ≤ τ) : CompletePossible a σ ν := by
  obtain ⟨i,hi⟩ := (hm.possible hr).lower hr
  exact ha.complete_no_holes hr hp ht i hn (hi.trans hl) hu

end RegularIntervalExample

section IntervalSizeExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} (hi : #I = ℵ₀)
    (ha : RegularInterval a) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, ℵ₀ < a i) :
    #{ν // Possible a ν} < lift.{w+1} (ℵ_ (4 : Ordinal.{w})) := by
  have h := ha.spectrum_size_lt hr (fun i => hi.trans_lt (hp i))
  rw [hi] at h
  simpa only [← aleph_zero, succ_aleph] using h

end IntervalSizeExample

section FourthSuccessorExample
open PCF
universe w

example (h : (2 : Cardinal.{w}) ^ ℵ₀ < ℵ_ Ordinal.omega0) :
    (ℵ_ Ordinal.omega0.{w}) ^ ℵ₀ < ℵ_ (Ordinal.omega (4 : Ordinal.{w})) := by
  have h' := aleph_omega_fourth_cof.{w}
  rw [fixedSets_cof_eq_power (le_refl ℵ₀) (by simp) (by simpa only [Point,mk_ord_toType] using h),
    Point,mk_ord_toType] at h'
  exact h'

end FourthSuccessorExample

section SeparatedProductsExample
open PCF PcfProject
universe w

example {I : Type w} {a : I → Cardinal.{w}} {J : Ideal I} {τ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame a J) (length τ)) (hp : 2 ^ #I < τ) :
    ∃ F : Set (Section a), τ ≤ #F ∧ ProductSeparated J F ∧ PositiveReader J F := by
  have hl := tcf_le_disagreementNumber hr hj ht h
  obtain ⟨F,hF,hs,hread⟩ := separated_realization hj (hp.trans_le hl)
  exact ⟨F,hl.trans_eq hF.symm,hs,hread⟩

end SeparatedProductsExample

section DisagreementCutExample
open PCF PcfProject
universe w

example {I : Type w} {a : I → Cardinal.{w}} {J : Ideal I} {τ L σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper) (ht : τ.IsRegular)
    (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ)
    (h : HasTrueCofinality (frame a J) (length τ)) (hp : 2 ^ #I < L) (hl : L ≤ τ) :
    ∃ b : I → Cardinal.{w}, (∀ i, 0 < b i ∧ b i ≤ a i) ∧
      disagreementNumber J (fun i => Point (b i)) = L := by
  obtain ⟨b,hb,he⟩ := exists_disagreement_cut hj hc hu hp
    (hl.trans (tcf_le_disagreementNumber hr hj ht h))
  exact ⟨b,fun i => ⟨(hb i).1,(hb i).2.trans_eq (mk_ord_toType _)⟩,he⟩

end DisagreementCutExample

section ProductBoxesExample
open PCF PcfProject
universe w

example {I X : Type w} {A : I → Type w} {J : Ideal I} {σ θ : Cardinal.{w}}
    (hj : J.IsProper) (hs : σ.IsRegular) (hi : #I < σ) (ht : σ ≤ θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (hθ : θ ^ #I = θ) (hl : θ < #X)
    (he : disagreementNumber J A = #X)
    (hc : ∀ i, covSize (A i) θ θ σ = #(A i)) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C = θ) ∧
      ∀ S : Set X, #S = θ → ∃ F ⊆ P, #F < σ ∧ S ⊆ ⋃₀ F := by
  apply (cover_iff_exact_size (hs.aleph0_le.trans ht) hl.le).mp
  have h := product_boxes hj hs hi ht hpow hl he (fun i =>
    CoverBound.enlarge (covSize_spec le_rfl (one_lt_aleph0.trans_le hs.aleph0_le)).1 (hc i).le)
  rwa [hθ] at h

end ProductBoxesExample

section SingularBoxesExample
open PCF PcfProject
universe w

example {I X : Type w} {A : I → Type w} {J : Ideal I} {σ θ : Cardinal.{w}}
    (hj : J.IsProper) (hs : σ.IsRegular) (hi : #I < σ) (hst : σ < θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (ht : θ.IsStrongLimit) (hc : θ.ord.cof < σ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (ha : ∀ i, θ ≤ #(A i)) (hcov : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C ≤ θ) ∧
      ∀ S : Set X, #S ≤ θ → ∃ F ⊆ P, #F < σ ∧ ⋃₀ F = S :=
  singular_product_boxes hj hs hi hst hpow ht hc hl he (fun i => Or.inr (ha i)) hcov

end SingularBoxesExample

section ExactRevisedEndpointExample
open PCF
universe w

example {θ L : Cardinal.{w}} (ht : θ.IsStrongLimit) (hs : θ.IsSingular) (hl : θ ≤ L) :
    ∃ σ < θ, exactRevisedPower L σ θ = L := by
  obtain ⟨σ,hσ,_,_,h⟩ := revised_gch_endpoint ht hs hl
  exact ⟨σ,hσ,h σ le_rfl θ (one_lt_aleph0.le.trans ht.aleph0_le) le_rfl⟩

end ExactRevisedEndpointExample

section StrictRevisedPowersExample
open PCF
universe w

example {θ σ L : Cardinal.{w}} (hl : θ < L) (hs : σ.IsRegular)
    (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L)
    (ht : θ.IsRegular) (hc : SmallProductTest L θ σ L) :
    strictExactRevisedPower L σ θ = L :=
  (strictExactRevisedPower_eq_iff ht hl hs hu hst hp).mpr hc

example {θ σ L : Cardinal.{w}} (hl : θ < L) (hs : σ.IsRegular)
    (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L)
    (ht : θ.ord.cof < σ) (hc : exactRevisedPower L σ θ = L) :
    SmallProductTest L θ σ L :=
  (exactRevisedPower_eq_iff ht hl hs hu hst hp).mp hc

end StrictRevisedPowersExample

section ProductCompletionExample
open PCF
universe w

example {I : Type w} {a : I → Cardinal.{w}} {S : Set I} {L σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular)
    (h : (completion (belowIdeal a (Order.succ L)) hs).Small S) :
    ∃ D : Set (Section (fun i : S => a i.val)), #D ≤ L ∧
      JointlyCofinal (fun i : S => a i.val) σ D := by
  obtain ⟨D,hD,hd⟩ := (jointCofinality_spec (fun i : S => hr i.val)
    (one_lt_aleph0.trans_le hs.aleph0_le)).1
  exact ⟨D,hD.trans ((completion_small_iff_joint_le hr hp hs).mp h),hd⟩

end ProductCompletionExample

section StationaryCoversExample
open PCF
universe w

example {σ μ : Cardinal.{w}} {c : Point σ → Cardinal.{w}} {S : Set (Point σ)}
    (hm : μ.IsSingular) (he : μ.ord.cof = σ) (hu : ℵ₀ < σ) (hc : Monotone c)
    (hi : ∀ i, σ ≤ c i) (ha : Factors (fun i => Order.succ (c i)) μ)
    (hcont : ∀ i ∈ PcfProject.StrictLimitPoints (univ : Set (Point σ)),
      c i ≤ ⨆ j : Iio i, c j.val)
    (hS : Stationary S) (hcf : ∀ i ∈ S, ℵ₀ ≤ Order.cof (Iio i))
    (h : ∀ i ∈ S, strictCov (Point (c i)) (c i) σ ℵ₀ ≤ Order.succ (c i)) :
    strictCov (Point μ) μ (Order.succ σ) 2 = Order.succ μ :=
  stationary_cover_eq hm he hu le_rfl hu hc hi ha hcont hS hcf h

end StationaryCoversExample

section LocalHullComparisonExample
open PCF
universe w

example {κ μ : Cardinal.{w}} (hi : ℵ₀ ≤ κ) (M N : Set (Point μ))
    (hc : IsCofinal (M ∩ N))
    (hb : ∀ x, #(Iio x) < κ → x ∈ N)
    (ha : ∀ y ∈ M ∩ N, (#(Iio y)).IsRegular → κ < #(Iio y) →
      ∀ x ∈ M, x < y → ∃ z ∈ M ∩ N, x ≤ z ∧ z < y)
    {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    (hm : ∀ y ∈ M, ∀ x ∈ M, h y x ∈ M)
    (hn : ∀ y ∈ N, ∀ x ∈ N, h y x ∈ N) :
    M ⊆ N :=
  hh.subset hm hn hb hc fun _ hy he ht =>
    ha _ hy (cofAnchor_regular he (hi.trans ht.le)) ht

end LocalHullComparisonExample

section SparseCutsExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {V : Set (Section a)}
    {μ θ L : Cardinal.{w}} (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hV : #V ≤ L) (hL : θ < L) :
    CoverBound (Point μ) θ θ 2 L :=
  hv.sparse_cover hr ht hx ha hb hall hV hL
end SparseCutsExample

section SparseReadingExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {μ θ L : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ) (hI : #I ≤ μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hL : θ < L) :
    (∃ V : Set (Section a), #V ≤ L ∧ AdaptiveCuts a (Order.succ θ) V) ↔
      CoverBound (Point μ) θ θ 2 L :=
  sparse_cuts_iff hr ht hx hI ha hb hall hL
end SparseReadingExample

section UniformRowsExample
open PCF
universe w
example {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, Order.succ ℵ₀ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ ℵ₀ < ν → ν ≤ μ → ν ∈ range a)
    (htail : ∀ ν ≤ μ, ν.IsSingular → ν.ord.cof ≤ ℵ₀ → Order.succ ℵ₀ < ν →
      ∃ d, SparseTail a (Order.succ ℵ₀) ν d) :
    CoverBound (Point μ) ℵ₀ ℵ₀ 2 (Order.succ μ) :=
  cover_of_sparse_tails hr le_rfl ha hb hall htail
end UniformRowsExample

section SparseDominationExample
open PCF
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ δ : Cardinal.{w}}
    (h : StrictCoverBound (Point μ) μ δ 2 (Order.succ μ))
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) :
    ∃ d, SparseTail a δ μ d ∧
      ∀ s t, s < t → ∃ ξ < μ, ∀ i, ξ < a i → d s i < d t i := by
  obtain ⟨D,hD,hd⟩ := h.sparse_dominating hm.aleph0_le hr
  exact hd.to_increasing hm hr hD
end SparseDominationExample

section CountableDominationExample
open PCF
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    {d : Point (Order.succ μ) → Section a} (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (h : SparseUniversal a (Order.succ ℵ₀) μ d) :
    ∃ D : Set (Section a), #D ≤ Order.succ μ ∧ SparseDominating a (Order.succ ℵ₀) μ D := by
  haveI : Infinite (Point (Order.succ μ)) := aleph0_le_mk_iff.mp
    ((hm.aleph0_le.trans (Order.le_succ _)).trans_eq (mk_ord_toType _).symm)
  obtain ⟨D,hD,hd⟩ := h.dominating (aleph0_pos.trans_le hm.aleph0_le) hr
  exact ⟨D,hD.trans_eq (mk_ord_toType _),hd⟩
end CountableDominationExample

section FixedUniversalityExample
open PCF
universe w
example {M : Cardinal.{w}} (ssh : ShelahStrong.{w}) (h : FixedPointUniform M)
    {X : Type w} {κ : Cardinal.{w}} (he : #X ≤ M) (hk : ℵ₀ ≤ κ)
    (hx : κ < #X) (hc : (#X).ord.cof ≤ κ) :
    Order.cof (FixedSets X κ) = Order.succ #X := by
  rw [(ssh.uniform_reduction).mp h X κ hk hx he,if_pos hc]
end FixedUniversalityExample

section SparseObstructionsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ δ : Cardinal.{w}}
    {P : Set (Set I)} (ssh : ShelahStrong.{w}) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (hp : #P ≤ Order.succ μ) (hs : ∀ S ∈ P, #S < μ)
    (hh : ∀ U : Ideal I, U.IsUltrafilterDual → (∀ ξ < μ, U.Eventually fun i => ξ < a i) →
      (∃ S : Set I, #S < δ ∧ U.Eventually S) → ∃ T ∈ P, U.Eventually T) :
    ∃ d : Point (Order.succ μ) → Section a, SparseUniversal a δ μ d := by
  obtain ⟨d,_,hd⟩ := ssh.uniform_catalogue hm hr ha hp hs
  exact ⟨d,fun U hu ht he => hd U ht (hh U hu ht he)⟩
end SparseObstructionsExample

section ImageCofinalityExample
open PCF PcfProject
universe w
example {I X : Type w} {a : I → Cardinal.{w}} {σ : Cardinal.{w}}
    (A : Ideal X) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (h : ∀ τ, ¬ ImagePossible A a σ τ) :
    imageCofinality A a σ = 0 := by
  have he := imageCofinality_spec A hr (one_lt_aleph0.trans_le hs.aleph0_le)
  exact le_bot_iff.mp (he.2 ((imageCofinal_iff hr hp hs).mpr fun τ ht => (h τ ht).elim))
end ImageCofinalityExample

section ImageCoveringExample
open PCF PcfProject
universe w
example {I X Y : Type w} {A : Ideal Y} {a : I → Cardinal.{w}} {σ κ τ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hs : 1 < σ) (ht : #Y ≤ κ) (h : ImagePossible A a σ τ) : τ ≤ imageCov A X κ σ :=
  (h.product_le hr hs).trans ((show ImageCoverBound A X κ σ (imageCov A X κ σ) from
    (imageCov_spec A X ht hs).1).product_le hr ha hb hs)
end ImageCoveringExample

section ImageRepresentationsExample
open PCF PcfProject
universe w
example {B Y : Type w} {A : Ideal Y} {b : B → Cardinal.{w}} {L σ κ : Cardinal.{w}}
    (hj : A.IsProper) (hk : ℵ₀ ≤ κ) (ht : #Y ≤ κ) (hl : κ < L) (hs : 1 < σ)
    (hr : ∀ i, (b i).IsRegular) (hb : ∀ i, κ < b i)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ L → ρ ∈ Set.range b) :
    L + sSup (ImageValues A L κ σ) ≤ imageCofinality A b σ := by
  rw [← imageSpectrum_eq hj hk ht hl]
  exact csSup_le' fun _ h => imageSpectrum_product_le h hr hb hall hs
end ImageRepresentationsExample

section ImageRefinementExample
open PCF PcfProject
universe w
example {X Y : Type w} {A : Ideal Y} {κ σ : Cardinal.{w}}
    (hj : A.IsProper) (hc : SetIdeal.CompleteBelow A σ) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hst : σ ≤ #Y) (ht : #Y ≤ κ) (hl : κ < #X) :
    ∃ (I : Type w) (a : I → Cardinal.{w}), Function.Injective a ∧
      (∀ ρ, ρ ∈ Set.range a ↔ ρ.IsRegular ∧ κ < ρ ∧ ρ ≤ #X) ∧
      imageCov A X κ σ = imageCofinality A a σ ∧
      imageCofinality A a σ = sSup (ImageSpectrum A #X κ σ) ∧
      imageCofinality A a σ = #X + sSup (ImageValues A #X κ σ) := by
  have hk := hs.aleph0_le.trans (hst.trans ht)
  obtain ⟨δ,hδ⟩ := mem_range_aleph_iff.mpr (hk.trans (hl.le.trans (Order.le_succ _)))
  obtain ⟨S,b,_,hr',hp',hb',_,hall'⟩ := full_aleph_interval hδ hk
  obtain ⟨U,_,hin,hU⟩ :=
    (show Set.SurjOn b Set.univ (b '' Set.univ) from Set.Subset.rfl).exists_subset_injOn_image_eq
  let a (i : U) := b i.val
  have hr (i : U) : (a i).IsRegular := hr' _
  have hp (i : U) : κ < a i := hp' _
  have hb (i : U) : a i < Order.succ #X := hb' _
  have hall (ρ) (hr : ρ.IsRegular) (hp : κ < ρ) (hb : ρ < Order.succ #X) : ρ ∈ Set.range a := by
    have hv := hall' ρ hr hp hb
    rw [← Set.image_univ,← hU] at hv
    obtain ⟨i,hi,he⟩ := hv
    exact ⟨⟨i,hi⟩,he⟩
  have he := imageCov_eq_cofinality hj hc hs hu hst ht hl hr hp
    (fun i => Order.lt_succ_iff.mp (hb i))
    (fun ρ h h₁ h₂ => hall ρ h h₁ (Order.lt_succ_iff.mpr h₂))
  refine ⟨U,a,(fun i j e => Subtype.ext (hin i.property j.property e)),?_,he,he.symm.trans (imageCov_eq_spectrum hj hc hs hu hst ht hl),
    he.symm.trans (image_cov_pp hj hc hs hu hst ht hl)⟩
  intro ρ
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨hr i,hp i,Order.lt_succ_iff.mp (hb i)⟩
  · exact fun h => hall ρ h.1 h.2.1 (Order.lt_succ_iff.mpr h.2.2)
end ImageRefinementExample

section DiagonalCoveringExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (J : Ideal (Point κ)) :
    (normalHull hk hu J).IsProper ↔
      ∃ K : Ideal (Point κ), K.IsProper ∧ IsNormalIdeal K ∧ Ideal.Le J K := by
  constructor
  · exact fun h => ⟨_,h,normalHull_normal hk hu J,le_normalHull hk hu J⟩
  · rintro ⟨K,hK,hn,he⟩ h
    exact hK ((normalHull_le hk hu hn).mpr he _ h)
end DiagonalCoveringExample

section NormalSpectrumExample
open PCF PcfProject
universe w
example {κ τ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (a : Point κ → Cardinal.{w}) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (ht : Possible a τ) :
    ∃ S : Set (Point κ), Generates a τ S ∧
      (NormalPossible a τ ↔ ¬ (normalHull hk hu (belowIdeal a τ)).Small S) := by
  obtain ⟨S,h⟩ := progressive_generator hr (fun i => (mk_ord_toType _).trans_lt (hp i)) ht
  exact ⟨S,h,h.normalPossible_iff hk hu hr hp⟩
end NormalSpectrumExample

section NormalCofinalityExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {I : Type w} (a : I → Cardinal.{w}) (hi : #I ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) :
    normalCofinalityOn a (Set.univ : Set (Point κ → I)) =
      sSup {τ | ∃ p : Point κ → I, NormalPossible (a ∘ p) τ} := by
  rw [normalCofinalityOn_eq hk hu hr hp (fun i => hi.trans_lt (hp i))]
  simp [NormalSpectrumOn]
end NormalCofinalityExample

section NormalPseudopowersExample
open PCF PcfProject
universe w
example {κ L : Cardinal.{w}} (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hL : κ < L)
    (h : ∀ ν : Cardinal.{w}, κ < ν → ν ≤ L → ν.ord.cof = κ → normalPP κ ν ≤ L) :
    sSup (NormalSpectrum κ L) = L := by
  rw [normalSpectrum_eq hk hu hL, add_eq_max (hu.trans hL).le]
  exact max_eq_left (csSup_le' fun _ ⟨_,hν,hv,hc,he⟩ => he.trans_le (h _ hν hv hc))
end NormalPseudopowersExample

section DiagonalSpectrumExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w}
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X)
    {a : Point κ → Cardinal.{w}} {τ : Cardinal.{w}} (ht : NormalPossible a τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X) :
    τ ≤ diagonalCov X κ := by
  have hc : DiagonalCoverBound X κ (diagonalCov X κ) := (diagonalCov_spec X hk hu hx).1
  obtain ⟨D,hD,hd⟩ := hc.cofinal hr ha hb
  exact ((hd id (Set.mem_univ _)).lower hk hu ht).trans hD
end DiagonalSpectrumExample

section NormalCovPPExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hx : κ < #X) (h : ∀ ν : Cardinal.{w}, κ < ν → ν ≤ #X → ν.ord.cof = κ →
      normalPP κ ν ≤ #X) :
    ∃ P : Set (Set X), #P ≤ #X ∧ (∀ C ∈ P, #C = κ) ∧
      ∀ g : Point κ → X, ∃ s : Point κ → P,
        Nonstationary {z | ¬ ∃ i < z, g z ∈ (s i).val} := by
  have hcov : DiagonalCoverBound X κ (diagonalCov X κ) := (diagonalCov_spec X hk hu hx.le).1
  rw [diagonal_cov_pp hk hu hx,add_eq_max (hu.trans hx).le,
    max_eq_left (csSup_le' (s := NormalValues κ #X) fun _ ⟨_,hν,hv,hc,he⟩ =>
      he.trans_le (h _ hν hv hc))] at hcov
  obtain ⟨P,hP,hc,hg⟩ := hcov
  refine ⟨P,hP,hc,fun g => ?_⟩
  obtain ⟨s,hs⟩ := hg g
  refine ⟨s,nonstationary_mono ?_ hs⟩
  exact fun z hz => ⟨trivial,hz⟩
end NormalCovPPExample

section NormalArithmeticExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} {X : Type w} (h : ShelahStrong.{w})
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ < #X) (hc : (#X).ord.cof ≠ κ) :
    diagonalCov X κ = #X := by
  rw [h.diagonal_cov hk hu hx,if_neg hc]
end NormalArithmeticExample

section GammaIdealImagesExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} (θ σ : Cardinal.{w})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hs : σ.IsRegular) :
    gammaCofinality a θ σ = sSup {τ | ∃ S : Set I, #S ≤ θ ∧
      CompletePossible (fun i : S => a i.val) σ τ} :=
  gammaCofinality_eq θ hr hp hs
end GammaIdealImagesExample

section GammaCovProductExample
open PCF PcfProject
universe w
example {X : Type w} {κ θ σ : Cardinal.{w}}
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ) (ht : θ ≤ κ) (hl : κ < #X) :
    sSup (GammaSpectrum #X κ θ σ) = gammaCofinality (regLabel κ #X) θ σ :=
  let c := cov_pp_window hs hu hst ht hl
  c.1.symm.trans c.2.2
end GammaCovProductExample

section GammaSupportSpectrumExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {θ σ : Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hst : σ < θ) :
    gammaCofinalityStrict a θ σ = sSup {τ | ∃ S : Set I, #S < θ ∧
      CompletePossible (fun i : S => a i.val) σ τ} :=
  gammaCofinalityStrict_eq hr hp hs ((one_lt_aleph0.trans_le hs.aleph0_le).trans hst)
end GammaSupportSpectrumExample

section StrictCovWindowExample
open PCF PcfProject
universe w
example {X : Type w} {κ θ σ : Cardinal.{w}}
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    sSup (GammaSpectrumStrict #X κ θ σ) = gammaCofinalityStrict (regLabel κ #X) θ σ :=
  let c := strictCov_four hs hu hst ht hl
  c.1.symm.trans c.2.2
end StrictCovWindowExample

section PpGeneratorTailsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {B : Set I} {μ : Cardinal.{w}}
    (h : Generates a (Order.succ μ) B) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (ha : PpProbe a μ)
    (hb : ∀ ξ < μ, ∃ i, ξ < a i ∧ a i < μ ∧ i ∉ B) :
    Order.succ μ < pseudopower μ := by
  refine ((ppAt_bounds hm le_rfl).1).lt_of_ne ?_
  intro e
  obtain ⟨ξ,hξ,hξ'⟩ := (h.tail_iff_pp hm hr hp ha).mpr e.symm
  obtain ⟨i,hi,hj,hn⟩ := hb ξ hξ
  exact hn (hξ' i hi hj)
end PpGeneratorTailsExample

section PpClubDichotomyExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hm : ∀ i, (k i).IsSingular)
    (hg : StrictMono k) (h : ContinuousBelow k) (hh : ∃ i, δ < k i)
    (hs : PcfProject.Stationary {i | pseudopower (k i) = Order.succ (k i)})
    (ht : ∀ i, Order.IsSuccLimit i → StarPcfBound k i) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, pseudopower (k i) = Order.succ (k i) := by
  refine (pp_club_indices hd hu hm hg h hh IsClub.univ (fun i _ => ht i)).resolve_right ?_
  rintro ⟨C,hc,hb⟩
  obtain ⟨i,he,hi⟩ := hs C hc
  exact (hb i hi).ne (Eq.symm he)
end PpClubDichotomyExample

section SparseSuccessorCutsExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}} {D : Set (Point δ)}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k) (h : ContinuousBelow k)
    (hb : ∀ i, δ < k i) (he : ∀ i, k i < ℵ_ δ.ord)
    (hw : ∀ i ∈ D, Order.succ (k i) < pseudopower (k i)) (hs : PcfProject.Stationary D) :
    ∃ i ∈ D ∩ StrictLimitPoints D, ∃ τ,
      OnSupport (fun j => Order.succ (Order.succ (k j))) (D ∩ Iio i) τ ∧
      Order.succ (k i) < τ := by
  by_contra! hn
  exact sparse_double_aleph hd hu hg h hb he (fun i hi => hw i hi.1) hn hs
end SparseSuccessorCutsExample

section DoubleCutSupportExample
open PCF PcfProject
universe w
example (ssh : ShelahStrong.{w}) :
    ∃ (κ : Cardinal.{w}) (k : Point ℵ₁ → Cardinal.{w}) (D : Set (Point ℵ₁)),
      κ.IsSingular ∧ κ.ord.cof = ℵ₁ ∧ PcfProject.Stationary D ∧ UnrestrictedRows k D ∧
      ∀ i ∈ D ∩ StrictLimitPoints D,
        IsGreatest {τ | Possible (fun j : ↥(D ∩ Iio i) =>
          Order.succ (Order.succ (k j.val))) τ} (Order.succ (k i)) := by
  obtain ⟨κ,k,D,hκ,he,_,_,_,_,_,_,hs,hw,hc,_⟩ :=
    ssh.unrestricted_vs_supported isRegular_aleph_one aleph0_lt_aleph_one
  exact ⟨κ,k,D,hκ,he,hs,hw,hc⟩
end DoubleCutSupportExample

section FinitePcfRowsExample
open PCF PcfProject
universe w
example {I X R : Type w} {a : I → Cardinal.{w}} {S : R → Set I}
    {b : X → Cardinal.{w}} {L : R → Set X} {τ : Cardinal.{w}}
    (h : FinitePcfRows a S b L) (hr : ∀ i, (a i).IsRegular)
    (hR : ℵ₀ ≤ #R) (ha : ∀ i, #R < a i) (U : Set R)
    (hu : ∀ ν, Possible (fun x : (⋃ r ∈ U, L r) => b x.val) ν → ν ≤ τ) :
    ∀ θ, OnSupport a (⋃ r ∈ U, S r) θ → θ ≤ τ :=
  (h.upper_iff hr hR ha U).mpr hu
end FinitePcfRowsExample

section BoundedPcfCutsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {μ τ : Cardinal.{w}}
    (h : BoundedPcfCuts a μ) (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ i, a i < μ) (ht : Possible a τ) :
    τ ≤ pseudopower μ :=
  h.le_pp hm hr hp hb ht
end BoundedPcfCutsExample

section PcfCutClubExample
open PCF PcfProject
universe w
example {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (h : ContinuousBelow k) (hg : StrictMono k)
    {i : Point δ} (hi : Order.IsSuccLimit i) (hu : ℵ₀ < δ) (hb : δ < k i) :
    (k i).IsSingular :=
  h.singular hg hi hu hb
end PcfCutClubExample

section FiniteSelectorsExample
open PCF PcfProject
universe w
example {X R : Type w} {τ : Cardinal.{w}} {b : X → Cardinal.{w}}
    (h : Possible b τ) (hr : ∀ x, (b x).IsRegular)
    (f : Fin 2 → R → Cardinal.{w}) (hf : ∀ c r, (f c r).IsRegular)
    (hp : ∀ c r, #X < f c r) (hw : ∀ x, ∃ c r, b x = f c r) :
    ∃ c, Possible (f c) τ :=
  h.finite_profiles hr f hf hp hw
end FiniteSelectorsExample

section ExceptionalPseudopowersExample
open PCF PcfProject
universe w
example {κ : Cardinal.{w}} (hκ : κ.IsSingular) (hu : ℵ₀ < κ.ord.cof)
    {k : Point κ.ord.cof → Cardinal.{w}} {S : Set (Point κ.ord.cof)}
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ i, κ.ord.cof < k i)
    (hb : ∀ i, k i < κ) (ht : ∀ η < κ, ∃ i, η < k i)
    {ξ : Cardinal.{w}} (hξ : ξ < κ)
    (hpp : ∀ η, ξ < η → η < κ → η.IsSingular → pseudopower η < κ)
    (hbig : ∀ i ∈ S, Order.succ (k i) < pseudopower (k i))
    (hsel : ∀ i ∈ S ∩ StrictLimitPoints S, SelectorPcfBound k S i) :
    ¬ PcfProject.Stationary S :=
  exceptional_pp_nonstationary hκ hu hg h hk hb ht hξ (fun η he hm hn _ => hpp η he hm hn)
    hbig hsel
end ExceptionalPseudopowersExample

section StationarySuccessorTransferExample
open PCF PcfProject
universe w
example {δ μ τ : Cardinal.{w}} {K : Ideal (Point δ)} {d k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hb : ∀ i, d i < μ)
    (hj : K.IsProper) (hn : IsNormalIdeal K)
    (he : ∀ ρ < μ, K.Eventually fun i => ρ < d i)
    (hw : ∀ i, d i ≤ Order.succ (Order.succ (k i)))
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame d K) (length τ)) :
    τ ≤ Order.succ (Order.succ μ) := by
  simpa only [finStep_succ, finStep_zero] using
    hn.tcf_le_finStep (n := 2) hd hu hl hm hk hc hr hb hj he
      (K.eventually_of_forall (by simpa only [finStep_succ, finStep_zero] using hw)) ht h
end StationarySuccessorTransferExample

section FiniteNormalCoverExample
open PCF PcfProject
universe w
example {δ μ : Cardinal.{w}} {S : Set (Point δ)} {d k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hp : ∀ i, δ < d i) (hb : ∀ i, d i < μ)
    (he : ∀ ρ < μ, (pointNS hd hu).Eventually fun i => ρ < d i)
    (hw : ∀ i, d i ≤ Order.succ (k i)) (hs : PcfProject.Stationary S) :
    OnSupport d S (Order.succ μ) := by
  have hw' : (pointNS hd hu).Eventually fun i => d i ≤ finStep (k i) 1 :=
    (pointNS hd hu).eventually_of_forall (by simpa only [finStep_succ,finStep_zero] using hw)
  obtain ⟨j,h⟩ := stationary_finStep_hit hd hu hl hm hk hc hr hp hb he hw' hs
  have hj : j.val = 0 := by omega
  simpa only [hj,finStep_succ,finStep_zero] using h
end FiniteNormalCoverExample

section FiniteSuccessorProbesExample
open PCF PcfProject
universe w
example {μ δ : Cardinal.{w}} (hm : μ.IsSingular) (hδ : δ = μ.ord.cof)
    (k : Point δ → Cardinal.{w}) (hp : Order.succ (Order.succ μ) ≤ pseudopower μ) :
    ∃ (I : Type w) (a : I → Cardinal.{w}) (g : Fin 2 → I) (r : Fin 2 → Point δ → I),
      SuccessorProbes a μ k g r :=
  finite_successor_probes hm hδ k (by simpa only [finStep_succ,finStep_zero] using hp)
end FiniteSuccessorProbesExample

section GeneratorBandsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {B : I → Set I} {S : Set I}
    {n : ℕ} {g : Fin n → I} (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : SmoothOn a a B) (hg : StrictMono (a ∘ g))
    {j : Fin n} (hw : OnSupport a S (a (g j))) :
    ∃ i ∈ S, ∀ l < j, i ∉ B (g l) := by
  obtain ⟨i,hi,hb⟩ := hw.meets_band hr hp h hg
  exact ⟨i,hi,hb.2⟩
end GeneratorBandsExample

section SimultaneousCutsExample
open PCF PcfProject
universe w
example {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    {S : Set (Point δ)} (hs : IsCofinal S) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ ξ < k i, ∃ z ∈ S, ξ < k z ∧ k z < k i := by
  apply continuous_club_hits hd hu hg hc hb ht
  intro ξ hξ
  obtain ⟨i,hi⟩ := ht _ hξ
  obtain ⟨j,hj,hl⟩ := hs i
  exact ⟨j,hj,hi.trans_le (hg.monotone hl),hb _⟩
end SimultaneousCutsExample

section FiniteTransferExample
open PCF PcfProject
universe w
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {k : Point μ.ord.cof → Cardinal.{w}} (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (hp : finStep μ 2 ≤ pseudopower μ)
    (hpp : ∀ i, pseudopower (k i) ≤ finStep (k i) 2) :
    ∃ C : Set (Point μ.ord.cof), IsClub C ∧
      {τ | μ ≤ τ ∧ Possible (fun i : C => finStep (k i.val) 2) τ} = {finStep μ 2} := by
  obtain ⟨C,hC,h⟩ := finite_successor_club hm hu hg hc hb ht hp (fun i _ _ => hpp i)
  exact ⟨C,hC,(h C (Set.Subset.refl _) hC.isCofinal (1 : Fin 2)).2⟩
end FiniteTransferExample

section GeneratorRequestsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}} {τ : Cardinal.{w}}
    {V : Set (Section a)} (h : CutExtension V τ)
    {i j : I} (hij : i ∈ determined V j) (hj : a j = τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    a i ≤ τ := by
  obtain ⟨T,hT,_,ht⟩ := h
  exact hT.le hr (ht j (hT.fiber hr hp hj) hij)
end GeneratorRequestsExample

section FullGeneratorSystemExample
open PCF PcfProject
universe w
example {I X : Type w} {a : I → Cardinal.{w}} {δ : Cardinal.{w}} (b : X → Cardinal.{w})
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ B, SmoothOn a b B ∧ ∀ x, pcfClosure a (B x) = B x := by
  obtain ⟨B,h⟩ := jech_above hr hd hu hi ha
  exact ⟨_,h.smooth b,fun x => h.closed (b x)⟩
end FullGeneratorSystemExample

section JechGeneratorsExample
open PCF PcfProject
universe w
example {I : Type w} {a : I → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B : Cardinal.{w} → Set I, (∀ τ, Generates a τ (B τ)) ∧
      (∀ τ, pcfClosure a (B τ) = B τ) ∧
      ∀ τ, ∀ i ∈ B τ, B (a i) ⊆ B τ := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  exact ⟨_,hB.generates,hB.closed,hB.transitive⟩
end JechGeneratorsExample

section InnerLabelsExample
open PCF PcfProject
universe w
example {I L : Type w} {a : I → Cardinal.{w}} {b : L → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (Set.range a ∩ Set.Iic #L).Finite) (hb : ∀ x, Possible a (b x)) :
    ∃ B, JechSystem a B ∧ ∀ τ x, OnSupport a (B τ) (b x) → B (b x) ⊆ B τ :=
  jech_tests_finite_initial hr hp hl hb
end InnerLabelsExample

section LocalGeneratorCompactnessExample
open PCF PcfProject
universe w
example {I L : Type w} {a : I → Cardinal.{w}} {k : L → Cardinal.{w}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (S : Set I)
    (hl : (Set.range a ∩ Set.Iic #L).Finite) (hb : ∀ x, Possible a (k x))
    (hk : ∀ ν, OnSupport a S ν → ν ∈ Set.range k) :
    ∃ B, JechSystem a B ∧ ∀ (Y : Type w) (c : Y → Cardinal.{w}),
      ∃ F : Set Y, F.Finite ∧ S ∩ (⋂ y ∈ F, B (c y)) = S ∩ (⋂ y, B (c y)) := by
  obtain ⟨B,hB,h⟩ := local_generator_compactness hr hp isRegular_aleph0 S hl hb
    (fun _ hh => hk _ (hh.onSupport hr))
  refine ⟨_,hB,fun Y c => ?_⟩
  obtain ⟨F,hF,e⟩ := h Y (B ∘ c) (fun y => OuterUnion.single isRegular_aleph0 B (c y))
  exact ⟨F,Set.finite_coe_iff.mp (mk_lt_aleph0_iff.mp hF),e⟩
end LocalGeneratorCompactnessExample

section OmegaSuccessorsExample

open PCF
universe u
variable {κ : Cardinal.{u}}

/-- Thin the finite-successor tower arbitrarily while retaining
  the full pseudopower value at its limit. -/
example (hk : ℵ₀ ≤ κ)
    (he : pseudopower (omegaStep κ) = Order.succ (omegaStep κ))
    {S : Set (ULift.{u} ℕ)} (hs : ∀ n : ℕ, ∃ m ≥ n, ULift.up m ∈ S) :
    OnSupport (fun i : ULift.{u} ℕ => finStep κ (i.down+1)) S
      (Order.succ (omegaStep κ)) :=
  omegaStep_support (r := ULift.up) hk (fun i => finStep_regular hk i.down) he
    (fun _ => rfl) hs

end OmegaSuccessorsExample

section FirstSupportCutExample
open PCF PcfProject
universe w
example {δ μ τ : Cardinal.{w}} {k a : Point δ → Cardinal.{w}}
    {S : Set (Point δ)} (hr : ∀ i, (a i).IsRegular)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hm : ∀ i, k i ≤ a i)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : OnSupport a S τ) (ht : τ < μ) (hn : τ ∉ Set.range a) :
    ∃ i ∈ StrictLimitPoints S, k i ≤ τ ∧ OnSupport a (S ∩ Set.Iio i) τ := by
  rcases hw.first_cut ht hr hm hg.monotone hc he with ⟨i,_,hi⟩ | h
  · exact (hn ⟨i,hi⟩).elim
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2.1⟩
end FirstSupportCutExample

section MinimalPpTailsExample
open PCF PcfProject
universe w

/-- The two extreme completeness cutoffs and the largest strict
width have the same value already under a single pp computation. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ) :
    ppGammaStrict μ μ ℵ₀ = ppGammaStrict μ μ μ.ord.cof := by
  have h := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  exact (ppGammaStrict_of_minimal_pp hm hμ le_rfl h hm.cof_ord_lt).trans
    (ppGammaStrict_of_minimal_pp hm hμ le_rfl le_rfl hm.cof_ord_lt).symm

/-- In particular the original ideal need not be an ultrafilter dual. -/
example {I : Type w} {a : I → Cardinal.{w}} {μ : Cardinal.{w}}
    (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ) (hi : #I < μ)
    (hu : ∀ ξ < μ, ∃ i, ξ < a i) :
    HasTrueCofinality (frame a (boundedTags a hm.pos)) (length (Order.succ μ)) := by
  refine tcf_of_minimal_pp hm hμ hi hr ha ?_
    (fun ξ hξ => ⟨ξ,hξ,fun _ h => le_of_not_gt h⟩)
  rintro ⟨ξ,hξ,hb⟩
  obtain ⟨i,h⟩ := hu ξ hξ
  exact h.not_ge (hb i trivial)

end MinimalPpTailsExample

section FeedbackScaleExample
open PCF PcfProject
universe w

/-- The support is allowed to depend on the output itself. In this
example it uses one specified row rather than a fixed set of points. -/
example {I : Type w} {μ : Cardinal.{w}} {a : I → Cardinal.{w}}
    (hm : μ.IsSingular) (hμ : pseudopower μ = Order.succ μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (U : Section a → Set I) (hu : ∀ v, #(U v) < μ) :
    ∃ f : Point (Order.succ μ) → Section a, ∀ t (v : Section a),
      ∃ r : Point (Order.succ μ), ∀ x > r, ∃ ξ < μ,
        ∀ i ∈ U (f t), ξ < a i → v i < f x i := by
  letI := Cardinal.noMaxOrder (isRegular_succ hm.aleph0_le).aleph0_le
  have hs : #(PUnit.{w+1}) ≤ μ := by
    simpa using (one_lt_aleph0.le.trans hm.aleph0_le)
  obtain ⟨f,_,hf⟩ := feedback_scale hm hμ hr ha hs
    (fun f t _ => U (f t)) (fun f t _ => hu (f t)) (by
      intro t
      obtain ⟨u,htu⟩ := exists_gt t
      exact ⟨u,fun _ _ h _ => congrArg U (h htu)⟩)
  exact ⟨f,fun t => hf t PUnit.unit⟩

end FeedbackScaleExample

section RowCaptureExample
open PCF PcfProject
universe w

/-- Once the prefix comparison holds, even all row terms over an
arbitrary seed S are captured by one initial segment. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {c : Point μ.ord.cof → Cardinal.{w}} (hg : Monotone c)
    (hc : Factors c μ) (hb : ∀ j, μ.ord.cof < c j)
    {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    {C S : Set (Point μ)} (hC : IsCofinal C)
    {F : Point (Order.succ μ) → Point μ → Point μ}
    {D : Set (Point (Order.succ μ))} {δ : Point (Order.succ μ)}
    (hd : D ⊆ Iio δ) (hl : δ ∈ StrictLimitPoints D)
    (hδ : μ.ord.cof < Order.cof (Iio δ))
    (hp : PrefixComparison h F D δ S C μ.ord.cof c) :
    ∃ ρ < μ, S ⊆ rowHull h F D (rowSeed C ρ) := by
  obtain ⟨i,hi⟩ := hp.subset hm hu hg hc hb hh hC hd hl hδ
  exact ⟨_,rowCut_lt hc i,fun _ hx => hi (subset_rowHull _ _ _ _ (Or.inr hx))⟩

end RowCaptureExample

section SingleBlockPpExample
open PCF PcfProject
universe w

/-- Sh:430, Claim 1.1, in the printed direction. -/
example {μ : Cardinal.{w}} (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hμ : pseudopower μ = Order.succ μ) :
    strictCov (Point μ) μ (Order.succ μ.ord.cof) 2 = Order.succ μ :=
  (minimal_pp_iff_single_cover hm hu).mp hμ

/-- The maximal strict width is available with the same bound. -/
example {X : Type w} {μ : Cardinal.{w}} (hX : #X = μ) (hm : μ.IsSingular)
    (hu : ℵ₀ < μ.ord.cof) (hμ : pseudopower μ = Order.succ μ) :
    strictCov X μ μ 2 = Order.succ μ :=
  strictCov_of_minimal_pp hX hm hu hμ hm.cof_ord_lt le_rfl one_lt_two
    ((show (2 : Cardinal.{w}) ≤ ℵ₀ by simp).trans hu.le)

end SingleBlockPpExample

section SpectrumSamplesExample
open PCF PcfProject
universe w

/-- Even when the ambient product itself cannot be thinned in place,
its cofinality can be recovered on a smaller support elsewhere. -/
example {μ σ θ τ : Cardinal.{w}} {l : Point θ → Cardinal.{w}}
    (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hl : ∀ ν, GammaRepresentable μ (Order.succ θ) σ ν → ν ∈ range l)
    (h : GammaRepresentable μ μ σ τ) : GammaRep μ θ σ τ :=
  (gammaRepresentable_succ_iff hm ht).mp
    ((gamma_iff_of_short_spectrum hm hs hσ hθ ht ht hl).mp h)

end SpectrumSamplesExample

section PpWidthStabilityExample
open PCF PcfProject
universe w

/-- When pp itself has a short jump over μ, it is already the
ordinary pseudopower using any larger domain bound below μ. -/
example {μ κ : Cardinal.{w}} {α : Ordinal.{w}}
    (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hk : μ.ord.cof ≤ κ) (hκ : κ < μ)
    (hj : pseudopower μ < ℵ_ (α + (Order.succ μ.ord.cof).ord)) :
    ppAt μ κ = pseudopower μ :=
  ppAt_eq_of_short_jump hm ha le_rfl hk hκ hj

end PpWidthStabilityExample

section CompletenessCutExample
open PCF PcfProject
universe w

/-- An application also to a possibly singular completeness cutoff. -/
example {μ σ θ κ : Cardinal.{w}} {α : Ordinal.{w}}
    (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (ht : θ < μ) (hw : θ < κ)
    (hj : ppGammaStrict μ (Order.succ θ) σ < ℵ_ (α + (Order.succ θ).ord)) :
    ppGammaStrict μ κ σ = ppGammaStrict μ (Order.succ θ) σ := by
  simp only [ppGammaStrict,gamma_iff_of_short_jump_any hm ha hσ hθ ht hw hj]

end CompletenessCutExample

section GeneratorCutTransferExample
open PCF PcfProject
universe w

/-- From witnesses on the limit points, recover the original
spectrum inclusion for every subset of them. -/
example {I : Type w} [LinearOrder I] [WellFoundedLT I]
    {a k : I → Cardinal.{w}} {μ : Cardinal.{w}} {S : Set I}
    {B : Cardinal.{w} → Set I}
    (h : CofinalGeneratorBound a k B S μ)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #I < a j)
    (hB : ∀ ν, Generates a ν (B ν))
    (hm : ∀ j, k j ≤ a j) (hg : Monotone k)
    (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hl : ∀ i ∈ StrictLimitPoints S, (k i).IsSingular)
    (ha : ∀ i ∈ StrictLimitPoints S, a i < μ)
    (hb : ∀ i ∈ StrictLimitPoints S, ∀ j ∈ S, j < i → a j < k i)
    (hu : ∀ i ∈ StrictLimitPoints S, pseudopower (k i) ≤ a i)
    {T : Set I} (ht : T ⊆ StrictLimitPoints S)
    {τ : Cardinal.{w}} (hτ : τ < μ) (hw : OnSupport a T τ) :
    τ ∈ range a :=
  h.transfer hr hp hB hm hg hc he hl ha hb hu τ hτ
    (hw.mono (ht.trans subset_union_right))

end GeneratorCutTransferExample

section OmegaLimitClubExample
open PCF PcfProject
universe w

/-- It already suffices that the original pp's have a bounded
finite jump on club many cuts, even a different one at each cut. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → ∃ n, pseudopower (k i) ≤ finStep (k i) n) :
    OmegaOneClub k μ := by
  refine hf.omega_of_pp_cuts hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  obtain ⟨n,hn⟩ := hcut i hi hl
  exact hn.trans ((finStep_lt_omegaStep _ n).le.trans (Order.le_succ _))

end OmegaLimitClubExample

section FinitePacketExample
open PCF PcfProject
universe w

/-- The ceiling can be at a different finite height at every cut;
only sufficiently high rows are being asserted here. -/
example {I : Type w} [LinearOrder I] {μ : Cardinal.{w}}
    {k : I → Cardinal.{w}} {i : I} {B : Cardinal.{w} → Set (I × ℕ)}
    {C : Set I} (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hw : pseudopower (k i) < omegaStep (omegaStep (k i)))
    (hrow : ∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ ε < i, ∃ r, RowPacket k B C i n ε r := by
  obtain ⟨N,hN⟩ := below_omegaStep hw
  exact ⟨N,fun n hn => rowPacket_of_pp hk hp hg hc hB hi hs hm hb
    (hN.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hn))) (hrow n)⟩

end FinitePacketExample

section TwoBlockClubExample
open PCF PcfProject
universe w

/-- It already suffices that the original pp's have a finite
additional jump beyond the first ω-limit on club many cuts, even a different one at each cut. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → ∃ n, pseudopower (k i) ≤ finStep (omegaStep (k i)) n) :
    OmegaOneClub k μ := by
  refine hf.omega_of_two_blocks hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  obtain ⟨n,hn⟩ := hcut i hi hl
  exact hn.trans_lt (finStep_lt_omegaStep _ n)

end TwoBlockClubExample

section PacketCriterionExample
open PCF PcfProject
universe w

/-- A jump at an arbitrary cut cannot be cured by changing the
generator construction before treating that row. -/
example {I : Type w} [LinearOrder I] {k : I → Cardinal.{w}}
    {C : Set I} {i : I} {n : ℕ}
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j) (h : RowEscape k C i n) :
    ∀ B, JechSystem (rowArray k) B → ∀ ε < i, ∀ r, ¬ RowPacket k B C i n ε r :=
  fun _ hB _ hε _ hR => hR.no_escape hε hk hp hB h

end PacketCriterionExample

section StationaryRowEscapesExample
open PCF PcfProject
universe w

/-- Disjoint windows can be chosen *simultaneously* for all cuts
in the stationary set, even though the ultrafilters depend on both
the cut and the window. -/
example {μ δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hn : ¬ OmegaOneClub k μ) :
    ∃ C ⊆ D, IsClub C ∧ ∃ S ⊆ C, PcfProject.Stationary S ∧
      ∃ b : ℕ → ℕ, StrictMono b ∧
        ∀ i ∈ S, ∀ t : ℕ, ∃ m ∈ Ico (b t) (b (t+1)), RowEscape k C i m := by
  obtain ⟨C,hc',hC,_,R,hR,N,S,hs,hS,h⟩ :=
    hf.stationary_windows_of_failure hm hd hu hk hb hg hc he hw hD hn
  let b : ℕ → ℕ := Nat.rec N (fun _ z => R z + 1)
  have hmono : StrictMono b := strictMono_nat_of_lt_succ (fun n =>
    Nat.lt_succ_of_le (hR (b n)))
  refine ⟨C,hc',hC,S,hs,hS,b,hmono,?_⟩
  intro i hi t
  obtain ⟨m,hm',hm''⟩ := (h i hi).2.2.2.2 (b t) (hmono.monotone (Nat.zero_le t))
  exact ⟨m,⟨hm'.1,Nat.lt_succ_of_le hm'.2⟩,hm''⟩

end StationaryRowEscapesExample

section CutPseudopowersExample
open PCF PcfProject
universe w

/-- At width cf L, the large alternative has constant width at all
cuts, not just on a cofinal set of successor indices. -/
example {L : Cardinal.{w}} (hm : L.IsSingular) (hu : ℵ₀ < L.ord.cof)
    (h : ¬ EventuallyGammaClosed L (Order.succ L.ord.cof) ℵ₀) :
    ∃ c : Point L.ord.cof → Cardinal.{w}, StrictMono c ∧ ContinuousBelow c ∧
      (∀ i, c i < L) ∧ (∀ ξ < L, ∃ i, ξ < c i) ∧
      ∀ i, (c i).IsSingular ∧ L ≤ ppAt (c i) L.ord.cof := by
  obtain ⟨c,hg,hc,hb,he,hp⟩ := large_pp_sequence hm hu hu.le hm.cof_ord_lt h
  refine ⟨c,hg,hc,fun i => (hb i).2,he,fun i => ?_⟩
  have hw := (Order.cof_le_cardinalMk _).trans (initial_small i).le
  simpa only [add_eq_max hu.le,max_eq_left hw] using hp i

end CutPseudopowersExample

section PpStrataExample
open PCF PcfProject
universe w

/-- Countable-cofinality crossings on a cofinal subset are already
enough to get ordinary crossings on a club of the original indices. -/
example {L δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i)
    (h : IsCofinal {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      Order.cof (Iio i) = ℵ₀ ∧ L ≤ pseudopower (k i)}) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, L ≤ pseudopower (k i) := by
  obtain ⟨C,hC,hp⟩ := (cofinal_pp_iff_club_above hm hd hg hc hb he isRegular_aleph0 hu).mp h
  refine ⟨C,hC,fun i hi => ?_⟩
  obtain ⟨hs,hsi,hg'⟩ := hp i hi
  exact hg' ((isRegular_cof (isSuccLimit_ord hsi.aleph0_le)).aleph0_le.trans_eq
    (hc.cof_eq_at hg hs))

end PpStrataExample

section DiagonalPpCutoffExample
open PCF PcfProject
universe w

/-- For cofinality ω₁ the classification gives an unconditional
club dichotomy, with a common bound L rather than a moving successor. -/
example {L : Cardinal.{w}} {k : Point (Order.succ ℵ₀) → Cardinal.{w}}
    (hm : L.IsSingular) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ ξ < L, ∃ i, ξ < k i) :
    ∃ C, IsClub C ∧ ((∀ i ∈ C, L ≤ pseudopower (k i)) ∨
      ∀ i ∈ C, pseudopower (k i) < L) := by
  obtain ⟨ρ,hr⟩ := ppCutoff_exists L (isRegular_succ (le_refl ℵ₀))
  obtain ⟨C,hC,h⟩ := PpCutoff.classification_succ le_rfl hr hm hg hc hb he
  refine ⟨C,hC,?_⟩
  by_cases hp : ρ ≤ ℵ₀
  · left
    intro i hi
    obtain ⟨hl,hs,hiff⟩ := h i hi
    exact hiff.mpr (hp.trans
      ((isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le.trans_eq (hc.cof_eq_at hg hl)))
  right
  intro i hi
  exact lt_of_not_ge fun hh => hp (((h i hi).2.2.mp hh).trans
    ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small i))))

end DiagonalPpCutoffExample

section RowGapThresholdExample
open PCF PcfProject
universe w

/-- At ω₁ the gap hypothesis uses ordinary pp. There is no need
to widen the products at countable limit cuts. -/
example {μ : Cardinal.{w}} {k : Point (Order.succ ℵ₀) → Cardinal.{w}}
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular)
    (hk : ∀ i, Order.succ ℵ₀ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point (Order.succ ℵ₀))} (hD : IsClub D)
    (hgap : ∀ i ∈ D, Order.IsSuccLimit i →
      ∀ t, omegaStep (k i) ≤ k t → pseudopower (k i) < omegaStep (k t)) :
    OmegaOneClub k μ := by
  exact hf.omega_of_alephOne_gap hm hk hb hg hc he hw hD hgap

end RowGapThresholdExample

section PrescribedPpSegmentsExample
open PCF PcfProject
universe w

/-- A single cutoff handles arbitrary admissible intermediate
singulars, not only entries in the given cofinal sequence. -/
example {L θ δ σ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    (h : EventuallyGammaClosed L θ σ)
    (hm : L.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hr : θ.IsRegular) (ht : θ < L)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < L) (he : ∀ η < L, ∃ i, η < k i) :
    ∃ ξ < L, θ ≤ ξ ∧ ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, ∀ η,
      ξ < η → η < k i → η.IsSingular → σ ≤ η.ord.cof → η.ord.cof < θ →
      ppGammaStrict η θ σ < k i := by
  obtain ⟨ξ,hξ,ht',C,hC,ha⟩ :=
    (eventuallyGammaClosed_iff_prescribed_club hm hd hu hr ht hg hc hb he).mp h
  exact ⟨ξ,hξ,ht',C,hC,fun i hi => (ha i hi).2.2.2⟩

end PrescribedPpSegmentsExample

section RowGapLocationExample
open PCF PcfProject
universe w

/-- A stationary set of low cuts already forces the internal
alternative, and we can test arbitrarily high individual rows. -/
example {μ θ : Cardinal.{w}} {k : Point (Order.succ θ) → Cardinal.{w}}
    (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hθ : ℵ₀ ≤ θ) (hk : ∀ i, Order.succ θ < k i)
    (hb : ∀ i, k i < μ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hlow : PcfProject.Stationary {i | ppAt (k i) θ < μ})
    (hn : ¬ OmegaOneClub k μ) (b : ℕ) :
    ∃ C : Set (Point (Order.succ θ)), IsClub C ∧ ∃ i ∈ C, ∃ m ≥ b, ∃ t,
      i < t ∧ t ∉ C ∧ (∀ j ∈ C, i < j → t < j) ∧
        RowCutTcf k C i m (finStep (k t) (m+1)) := by
  rcases hf.high_or_internal hm hθ hk hb hg hc he hw hn with ⟨D,hD,h⟩ | h
  · obtain ⟨i,hi,hD'⟩ := stationary_meets_club hlow hD
    exact ((h i hD').2.2.not_gt hi).elim
  obtain ⟨C,_,hC,_,R,_,N,S,hsub,hS,hs⟩ := h _ IsClub.univ
  obtain ⟨i,hi,hi'⟩ := stationary_meets_club hS hC
  obtain ⟨m,hmb,t,hit,hnt,hb',_,_,hr⟩ := (hs i hi).2.2.2.2 (max N b) (le_max_left _ _)
  exact ⟨C,hC,i,hi',m,(le_max_right _ _).trans hmb.1,t,hit,hnt,hb',hr⟩

end RowGapLocationExample

section UnsplitCutsExample
open PCF PcfProject
universe w
variable {J : Type w} {d : J → Cardinal.{w}} {S : Set J} {ρ : Cardinal.{w}}

/-- Peel a given representative *inside* it. The smaller support
does not merely contain its coordinate labels; it contains each
spectral fibre it meets, for every choice of the witnessing ultra. -/
example (hr : ∀ j, (d j).IsRegular) (hp : ∀ j, #J < d j)
    (hg : Generates d ρ S) :
    ∃ T ⊆ S, Generates d ρ T ∧ pcfClosure d T = T ∧
      ∀ τ, OnSupport d T τ → ¬ OnSupport d Tᶜ τ := by
  obtain ⟨T,⟨ht,hg'⟩,hu⟩ := hg.unsplit_subset hr hp
  exact ⟨T,ht,hg',hu.closed hr,hu⟩

end UnsplitCutsExample

section SpectralKernelExample
open PCF PcfProject
universe w
variable {J : Type w} {d : J → Cardinal.{w}}

/-- Use all spectral labels. A failed choice produces one diagonal
witness, not an arbitrary family of pairwise failures. -/
example (hr : ∀ j, (d j).IsRegular) (hp : ∀ j, #J < d j)
    (hn : ¬ ∃ C, SpectralSystem d (fun x : {ν // Possible d ν} => x.val) C) :
    ∃ B : {ν // Possible d ν} → Set J,
      (∀ x, Generates d x.val (B x) ∧ UnsplitSpectrum d (B x)) ∧
      ∃ y, SpectralLeak d (fun x : {ν // Possible d ν} => x.val) B y := by
  classical
  let X := {ν // Possible d ν}
  let b := fun x : X => x.val
  choose A hA using fun x : X => progressive_generator hr hp x.property
  choose B hB using fun x => (hA x).unsplit_subset hr hp
  refine ⟨B,fun x => ⟨(hB x).1.2,(hB x).2⟩,?_⟩
  have hmain := spectralSystem_iff_no_leak (b := b) hr hp Subtype.val_injective
    (fun τ => ⟨fun h => ⟨⟨τ,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩)
  by_contra! h
  exact hn (hmain.mpr ⟨B,fun x => (hB x).1.2,fun x => (hB x).2,h⟩)

end SpectralKernelExample

section PersistentPacketExample
open PCF PcfProject
universe w
variable {η μ : Cardinal.{w}} {b : Point η → Cardinal.{w}}

/-- The same missing label realizes every free choice on the selected
levels. In particular, we do not choose a single selector of the
finite packets and tacitly claim that it has the required tcf. -/
example (hf : FiniteRowClub b μ) (hd : η.IsRegular) (hu : ℵ₀ < η)
    (hk : ∀ i, η < b i) (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) (D : Set (Point η)) (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun i => Order.succ (omegaStep (b i))) E τ ∧
      τ ∉ range (fun i => Order.succ (omegaStep (b i))) ∧
      ∃ (F : ℕ → Set (Point η)) (R : Set ℕ) (t : Point η),
        (∀ n, (F n).Finite) ∧ IsCofinal R ∧ Order.cof (Iio t) = ℵ₀ ∧
        ∀ V : PcfProject.Ideal ℕ, V.IsUltrafilterDual → V.Eventually R →
          (∀ m, V.Eventually fun n => m ≤ n) →
          ∃ U : PcfProject.Ideal (Point η × ℕ), U.IsUltrafilterDual ∧
            (∀ S : Set ℕ, U.Eventually (packetIndex F S) ↔ V.Eventually S) ∧
            U.Eventually (fun p => rowArray b p < b t) ∧
            (∀ ξ < b t, U.Eventually (fun p => ξ < rowArray b p)) ∧
            HasTrueCofinality (frame (rowArray b) U) (length τ) := by
  obtain ⟨E,hE,hc',τ,ht,hactual,hmiss,F,R,t,hF,hR,_,hco,_⟩ :=
    hf.countable_packet_of_failure hd hu hk hg hc he hw hbad hD
  exact ⟨E,hE,hc',τ,ht,hactual,hmiss,F,R,t,hF.1,hR.1,hco,fun _ =>
    hR.lift_ultra hF (fun i => (hu.trans (hk i)).le) (fun i => (mk_ord_toType η).trans_lt (hk i))⟩

end PersistentPacketExample

section UniformTailPacketExample
open PCF PcfProject
universe w
variable {η μ : Cardinal.{w}} {b : Point η → Cardinal.{w}}

/-- For every original horizontal witness the coordinate map induces
a preassigned proper ideal of the same true cofinality and limit,
on every cofinal subset of one chosen sequence of heights. -/
example (hf : FiniteRowClub b μ) (hd : η.IsRegular) (hu : ℵ₀ < η)
    (hk : ∀ i, η < b i) (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) (D : Set (Point η)) (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun i => Order.succ (omegaStep (b i))) E τ ∧
      τ ∉ range (fun i => Order.succ (omegaStep (b i))) ∧
      ∃ (F : ℕ → Set (Point η)) (p : Point η → ℕ → Point η),
        (∀ n, (F n).Finite) ∧ ∀ U : PcfProject.Ideal (Point η), U.IsUltrafilterDual →
        U.Eventually E →
        HasTrueCofinality (frame (fun i => Order.succ (omegaStep (b i))) U) (length τ) →
          ∃ (R : Set ℕ) (t : Point η), IsCofinal R ∧ Order.cof (Iio t) = ℵ₀ ∧
            U.Eventually (Iio t) ∧ ∀ S ⊆ R, IsCofinal S →
              let H := fun i => {n ∈ S | rowArray b (packetCoord p i n) < b t}
              let J := rowTailIdeal U (packetCoord p) H
              J.IsProper ∧ J.Eventually (packetIndex F univ) ∧
                J.Eventually (fun x => rowArray b x < b t) ∧
                (∀ ξ < b t, J.Eventually fun x => ξ < rowArray b x) ∧
                HasTrueCofinality (frame (rowArray b) J) (length τ) := by
  obtain ⟨E,hE,hc',τ,ht,hactual,hmiss,B,F,p,hB,hp,h⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hD
  refine ⟨E,hE,hc',τ,ht,hactual,hmiss,F,p,hp.finite,fun U hU hC hτ => ?_⟩
  obtain ⟨R,t,hR,hcut,_,hcf,_,_,_,hl,_⟩ := h U hU hC hτ
  refine ⟨R,t,hR.1,hcf,hl,fun S hS hs => ?_⟩
  obtain ⟨hj,hb,hl'⟩ := hcut.limit hU.1 hS hs
  obtain ⟨_,hj',_,hτ'⟩ := hp.tcf (fun i => (hu.trans (hk i)).le)
    (fun i => (mk_ord_toType η).trans_lt (hk i)) hw hB hU hC hτ (hcut.1.2 S hS hs)
  exact ⟨hj,hj',hb,hl',hτ'⟩

end UniformTailPacketExample

section GraphHeightPacketExample
open PCF PcfProject
universe w
variable {μ : Cardinal.{w}} {b : Point (Order.succ (ℵ₀ : Cardinal.{w})) → Cardinal.{w}}

/-- When the base sequence has length ω₁, every actual witness
has a deterministic site assignment inside each cofinal thinning. -/
example (hf : FiniteRowClub b μ) (hk : ∀ i, (Order.succ (ℵ₀ : Cardinal.{w})) < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) (A : Set (Point (Order.succ (ℵ₀ : Cardinal.{w})))) (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun i => Order.succ (omegaStep (b i))) E τ ∧
      τ ∉ range (fun i => Order.succ (omegaStep (b i))) ∧
      ∃ (F : ℕ → Set (Point (Order.succ (ℵ₀ : Cardinal.{w})))) (p : Point (Order.succ (ℵ₀ : Cardinal.{w})) → ℕ → Point (Order.succ (ℵ₀ : Cardinal.{w}))),
        (∀ n, (F n).Finite) ∧ ∀ U : PcfProject.Ideal (Point (Order.succ (ℵ₀ : Cardinal.{w}))), U.IsUltrafilterDual →
        U.Eventually E →
        HasTrueCofinality (frame (fun i => Order.succ (omegaStep (b i))) U) (length τ) →
          ∃ (R : Set ℕ) (t : Point (Order.succ (ℵ₀ : Cardinal.{w}))), IsCofinal R ∧ Order.cof (Iio t) = ℵ₀ ∧
            ∀ S ⊆ R, IsCofinal S → ∃ (D : PcfProject.Ideal ℕ) (r : ℕ → Point (Order.succ (ℵ₀ : Cardinal.{w}))),
              D.Eventually S ∧ GraphPacket b F p U D (b t) τ r := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,_,F,p,_,hm,h⟩ :=
    hf.coupling_of_failure (isRegular_succ le_rfl) (Order.lt_succ _) hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,F,p,hm.finite,fun U hU hC hτ => ?_⟩
  obtain ⟨R,t,hcut,_,hcf,_,_,_,hl,_,hgraph⟩ := h U hU hC hτ
  refine ⟨R,t,hcut.1.1,hcf,hgraph.mp ⟨Iio t,?_,hl⟩⟩
  apply le_aleph0_iff_set_countable.mp
  exact Order.lt_succ_iff.mp ((mk_Iio_lt t (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq
    (mk_ord_toType (Order.succ (ℵ₀ : Cardinal.{w}))))

end GraphHeightPacketExample

section PacketGraphsExample
open PCF PcfProject
universe w
variable {I X : Type w} {k : I → Cardinal.{w}} {τ : Cardinal.{w}}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : PcfProject.Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ}
  {V : PcfProject.Ideal X} {b : X → Cardinal.{w}}

/-- Read the iterated product in its original two domains.
A bounded number of heights is not asserted. -/
example (hs : PacketGraphSum k F p U H g τ f V b)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hu : U.IsUltrafilterDual) (he : HasHeightEscape U) :
    ∃ G : I → ℕ, (∀ x, U.Eventually fun i => f x i ∈ Icc (g i) (G i)) ∧
      (∀ x, HasTrueCofinality (frame (fun i => finStep (k (p i (f x i))) (f x i + 1)) U)
        (length (b x))) ∧ HasTrueCofinality (frame b V) (length τ) := by
  obtain ⟨G,hG⟩ := he.bound hs.small f
  exact ⟨G,fun x => U.eventually_mono (hG x) (fun i hi => ⟨(hs.entry x).1 i,hi⟩),
    hs.graph_product hk hp hu,hs.outer⟩

end PacketGraphsExample

section SinglePacketExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {τ : Cardinal.{w}}
  {C : Set I} {B : Cardinal.{w} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {W : PcfProject.Ideal I}
  {H : I → Set ℕ} {g : I → ℕ}

/-- The varying-row cofinality and its replacement live on the same
ultrafilter; no bounded set of heights is large. -/
example (hs : SinglePacketGraph k F p W H τ g)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (m : ℕ) :
    (W.Eventually fun i => g i ∈ H i ∧ m ≤ g i) ∧
      HasTrueCofinality (frame (fun i => finStep (k i) (g i + 1)) W) (length τ) ∧
      HasTrueCofinality (frame (fun i => finStep (k (p i (g i))) (g i + 1)) W) (length τ) :=
  ⟨W.eventually_mono (W.eventually_and hs.entry (hs.diverges hm hk hp m))
    (fun _ hi => ⟨hi.1.1,hi.2⟩),hs.source,hs.replacement⟩

end SinglePacketExample

section StrictPacketExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {τ : Cardinal.{w}}
  {C : Set I} {B : Cardinal.{w} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : PcfProject.Ideal I}

/-- Prescribe heights bigger than any given lower barrier on every
rank, and keep all products over a single selected ultrafilter. -/
example (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {Z : Set I} (hz : U.Eventually Z) (d : I → ℕ) (hd : Set.InjOn d Z) (f : ℕ → ℕ) :
    ∃ (g : ℕ → ℕ) (W : PcfProject.Ideal I), StrictMono g ∧ (∀ n, f n < g n) ∧
      W.Eventually (C ∩ Z : Set I) ∧ SinglePacketGraph k F p W (fun i => Ioi (f (d i))) τ (g ∘ d) :=
  h.strict_graph hk hp hw hB hu hc ht hn hz d hd (fun n => Ioi (f n))
    (fun n m => ⟨max (f n+1) m,Nat.lt_of_succ_le (le_max_left (f n+1) m),le_max_right _ _⟩)

end StrictPacketExample

section FrechetLadderExample
open PCF PcfProject
universe w
variable {I : Type w} {a : I → Cardinal.{w}} {K V : PcfProject.Ideal I}
  {μ ρ b ν : Cardinal.{w}}

/-- A controlled row gives a scale already on the ladder ideal. -/
example (h : SpectralTrace a K (horizontalFloor μ ρ b) b) (hb : b < μ) :
    HasTrueCofinality (frame a K) (length b) :=
  h.2 (if_pos hb)

/-- An uncontrolled row cannot move below the chosen floor on
any ultrafilter extending that same ladder ideal. -/
example (h : SpectralTrace a K (horizontalFloor μ ρ b) b) (hb : μ ≤ b)
    (hv : V.IsUltrafilterDual) (hl : K.Le V)
    (ht : HasTrueCofinality (frame a V) (length ν)) : ρ ≤ ν ∧ ν ≤ b := by
  simpa only [horizontalFloor,if_neg hb.not_gt] using h.1 V hv hl ν ht

end FrechetLadderExample

section PacketGateExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {B : Cardinal.{w} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {T : Set I} {τ : Cardinal.{w}}
  {W : PcfProject.Ideal (I × ℕ)}

/-- Preserve the readout of each fixed finite row, with no upper
bound on its label, and independently keep one large set per row. -/
example (h : GateRealization k B F p T τ W) (hk : ℵ₀ ≤ #T)
    (Z : ℕ → Set (I × ℕ)) (hz : ∀ n, W.Eventually (Z n)) :
    ∃ (g : I → ℕ) (V : PcfProject.Ideal I), SinglePacketGraph k F p V (fun _ => univ) τ g ∧
      (∀ n, V.Eventually fun i => (i,g i) ∈ Z n) ∧
      ∀ n (ρ : Cardinal.{w}),
        HasTrueCofinality (frame (fun z => finStep (k z.1) (n+1)) W) (length ρ) ↔
          HasTrueCofinality (frame (fun i => finStep (k i) (n+1)) V) (length ρ) := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  have hc : #(ULift.{w} ℕ) ≤ #T := by simpa [mk_nat] using hk
  obtain ⟨g,V,hg,_⟩ := h _ hc (fun n => Z n.down) (fun _ => hz _)
    (fun n z => (z.1,n.down+1))
  exact ⟨g,V,hg.packet,fun n => hg.keep ⟨n⟩,fun n => hg.readout ⟨n⟩⟩

end PacketGateExample

section PrescribedHeightExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {F : ℕ → Set I} {p : I → ℕ → I}
  {U : PcfProject.Ideal I} {τ : Cardinal.{w}}

/-- Even the menu and site-dependent lower bound can be prescribed
in the success branch; the two true values still use the old law. -/
example (H : I → Set ℕ) (hH : ∀ i, IsCofinal (H i)) (l : I → ℕ)
    (h : HeightCone U (fun g => ∀ i, g i ∈ H i) (JointHeightValue k F p U τ)) :
    ∃ g : I → ℕ, (∀ i, g i ∈ H i ∧ l i < g i) ∧
      HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length τ) ∧
      HasTrueCofinality (frame (fun i => finStep (k (p i (g i))) (g i+1)) U) (length τ) := by
  obtain ⟨d,hd⟩ := h
  choose g hg hb using fun i => hH i (max (d i) (l i) + 1)
  exact ⟨g,fun i => ⟨hg i,lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le (hb i))⟩,
    (hd g hg (U.eventually_of_forall fun i =>
      lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le (hb i)))).2⟩

end PrescribedHeightExample

section BadHeightExample
open PCF PcfProject
universe w
variable {I : Type w} {k : I → Cardinal.{w}} {U : PcfProject.Ideal I} {τ : Cardinal.{w}}

/-- Whatever finite set of sites is prescribed, all sufficiently
high genuine row labels have to come from outside its ω-blocks. -/
example (h : FiniteRowTranspose k U τ) {Z : Set I} (hz : Z.Finite) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ j, (∀ i ∈ Z, omegaStep (k j) ≠ omegaStep (k i)) ∧
      HasTrueCofinality (frame (fun i => finStep (k i) (n+1)) U)
        (length (finStep (k j) (n+1))) := by
  obtain ⟨b,hb,⟨m,hm⟩,_,he⟩ := h
  choose d hd using he
  obtain ⟨v,hv⟩ := (hz.image d).bddAbove
  refine ⟨max m v,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := (hm n ((le_max_left _ _).trans hn)).2
  refine ⟨j,fun i hi => hd i n ((hv (Set.mem_image_of_mem d hi)).trans
    ((le_max_right _ _).trans hn)) j hj,?_⟩
  rw [hj]
  exact hb n

end BadHeightExample

section AdjacentJumpExample
open PCF PcfProject
universe w
variable {I : Type w} [LinearOrder I] {k : I → Cardinal.{w}} {E : Set I} {τ : Cardinal.{w}}

/-- One genuine adjacent change, with every standard shift of the
same graph also carrying a true cofinality on that very ladder. -/
example (h : FrechetJump k E τ) :
    ∃ (e : ℕ → I) (g : I → ℕ) (ν ρ : Cardinal.{w}), StrictMono e ∧
      (∀ m, e m ∈ E) ∧ ν ≠ ρ ∧
      let K := (PcfProject.Ideal.finiteSet ℕ).pushforward e
      HeightDiverges K g ∧
      HasTrueCofinality (frame (pairedRow k g) K) (length ν) ∧
      HasTrueCofinality (frame (pairedRow k (fun i => g i+1)) K) (length ρ) ∧
      ∀ n : ℕ, ∃ σ : Cardinal.{w}, HasTrueCofinality
        (frame (pairedRow k (fun i => g i+n)) K) (length σ) := by
  obtain ⟨U,g,hu,_,he⟩ := h
  obtain ⟨e,ν,ρ,b,hm,hE,hd,_,hν,hρ,hj,hb,_⟩ := he E hu.sites (fun n i => g i+n)
  refine ⟨e,g,ν,ρ,hm,fun m => (hE m).1,?_,hd,hν,hρ,fun n => ⟨b n,hb n⟩⟩
  rcases hj with ⟨_,hl⟩|⟨hl,rfl⟩
  · exact hl.ne
  exact hl.ne'

end AdjacentJumpExample

section SlabExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {e : ℕ → Point δ} {B : Cardinal.{w} → Set (Point δ × ℕ)}

/-- A small *mixed-only* spectrum gives a true scale on a whole
slab, not just on one choice of a graph through it. -/
example (h : RawSlabAlternative k e B τ) (hδ : δ = Order.succ ℵ₀)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i) (ht : τ < μ)
    (hs : #(mixedGridValues k e τ) < lift.{w+1} Invariants.boundingNumber) :
    ∃ d, HasTrueCofinality (frame (rowArray k)
      (heightSlab ((PcfProject.Ideal.finiteSet ℕ).pushforward e) (fun i n => (i,n+1)) d))
        (length τ) := by
  by_contra hn
  exact hs.not_ge (h.mixed hδ hg he ht hn)

end SlabExample

section TerminalCutExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- With only an upper estimate available, a cut of uncountable
cofinality already reads the exact terminal value. -/
example (h : CutLaw C i U) (hm : μ.IsSingular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hi : Order.cof (Iio i) ≠ ℵ₀)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ Set.range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hle : τ ≤ Order.succ (omegaStep (k i))) :
    τ = Order.succ (omegaStep (k i)) :=
  hle.antisymm (h.lower_terminal_of_uncountable hm hu hk hb hc hg hx hi hw hr ht)

end TerminalCutExample

section ForwardTerminalExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- A bounded number of ω-blocks is enough to keep the same cut and
an original-law-large set of sites. This includes upward escapes
which are still below the second ω-limit. -/
example (h : TerminalAlternative k C i U τ) (hle : τ ≤ omegaStep (omegaStep (k i))) :
    ∃ Y ⊆ C, U.Eventually Y ∧ StableTerminal k Y i τ ∧ τ ≤ pseudopower (k i) := by
  obtain ⟨Y,hY,he,ht⟩ := h.near (n := 2) hle
  exact ⟨Y,hY,he,ht.1,ht.2.2.2.2⟩

end ForwardTerminalExample

section OmegaSquareExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- Local completeness below the ω² cap at an uncountably cofinal
cut. Neither least failure nor a preassigned Fréchet trace occurs. -/
example (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ Set.range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hle : τ ≤ omegaSquareStep (k i)) :
    τ ∈ Set.range (horizontalRow k 0) := by
  by_contra hn
  exact hle.not_gt (h.omegaSquare_lt hk hp hc hg hx hs hw hr hcf hlt ht hn)

end OmegaSquareExample

section SameEdgeExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- Every extension above the missing height, including its immediate
successor, reads the original terminal value under the same law. -/
example (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ Set.range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ Set.range (horizontalRow k 0))
    (hm : τ ≤ omegaStep (omegaStep (k i))) :
    ∃ g, HeightDiverges U g ∧
      ¬ HasTrueCofinality (frame (pairedRow k g) U) (length τ) ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j + 1)) U) (length τ) := by
  obtain ⟨g,hd,ν,_,hn',hv,hf⟩ := h.last_of_double hk hp hc hg hx hs hw hr hlt ht hn hm
  exact ⟨g,hd,fun hh => hn' (unique_tcf _ hv hh),
    hf _ (U.eventually_of_forall fun _ => Nat.lt_succ_self _)⟩

end SameEdgeExample

section UniformSlabExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}

/-- A constant cutoff never suffices on this same support. -/
example {X : Set (Point δ)} {g : Point δ → ℕ} (h : UniformEdgeAt k X i g τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hτ : τ.IsRegular) {hi : ∃ j, j < i} (m : ℕ) :
    ¬ HasTrueCofinality (frame (rowArray k)
      (heightSlab (cutWindow X i hi) (fun j n => (j,n+1)) (fun _ => m))) (length τ) := by
  intro ht
  have he := (h.slab_iff hk hp hτ _).mp ht
  obtain ⟨hst,_,hd,_,_⟩ := h
  let K := cutWindow X i hi
  have hK : K.IsProper := strict_cut_proper hst.2.1
  exact hK.not_eventually_false
    (K.eventually_mono (K.eventually_and he (hd m)) fun _ hj => hj.1.not_ge hj.2.le)

end UniformSlabExample

section StationaryJumpExample
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i : Point δ} {d : ℕ}

/-- Even one sufficiently large tail counterexample entails a real
prefix excess; the converse would not follow from the definition. -/
example (hs : ℵ₀ ≤ k i) (h : TailJumpSystem k C i d) : OmegaPrefixExcess k C i := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨U,hu,hl⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  obtain ⟨hc,τ,ht,hv⟩ := hA U hu hl
  have hlt := (omegaStep_singular (hs.trans (lt_omegaStep _).le)).isSuccLimit.succ_lt
    (lt_omegaStep (omegaStep (k i)))
  exact ⟨τ,hlt.trans ht,U,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hc.sites,hv⟩

end StationaryJumpExample

section CoincidenceExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {D : Set (Point δ)} {i : Point δ} {U : PcfProject.Ideal (Point δ)}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ}

/-- The upper two-block case has another, distinct true value at
the very same cut. No upper bound on the second value is used. -/
example (h : LinkedReceivers k D P r f i U τ) (hl : horizontalRow k 0 i < τ)
    (hb : τ ≤ omegaStep (omegaStep (k i))) :
    ∃ d V, CutLaw (P (f d)) i V ∧ ∃ ρ > τ,
      HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) := by
  obtain ⟨d,hd⟩ := h.1 hl
  obtain ⟨A,ha,hA⟩ := hd d le_rfl
  obtain ⟨V,hv,he⟩ := exists_ultrafilterDual_ideal_extending _ ha.proper
  obtain ⟨hc,ρ,hρ,ht⟩ := hA V hv he
  exact ⟨d,V,hc,ρ,hb.trans_lt hρ,ht⟩

end CoincidenceExample

section OmissionExample
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {E R : Set (Point δ)} {i : Point δ} {U V : PcfProject.Ideal (Point δ)}
  {B : Cardinal.{w} → Set (Point δ × ℕ)}

/-- Every missing value at the same cut is identical, even when
the ultrafilters have different supports on the inner club. -/
example (h : DominantTrace k μ B E R) (hU : CutLaw R i U) (hV : CutLaw R i V)
    (ht : TerminalDefect k μ U τ) (hn : TerminalDefect k μ V ν) : τ = ν :=
  (h i U τ hU ht).2.1.unique (h i V ν hV hn).2.1

end OmissionExample

section CoherentJumpExample
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {E T A H : Set (Point δ)} {i ε : Point δ} {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ}

/-- The two tail ideals need not agree: making a second club
restriction cannot change the prefix maximum. -/
example (ha : CoherentAt k μ E T S p q ε A i τ)
    (hb : CoherentAt k μ E T S p q ε H i ν) : τ = ν := by
  obtain ⟨_,_,_,ht,_,_⟩ := ha
  obtain ⟨_,_,_,hv,_,_⟩ := hb
  exact ht.unique hv

/-- All the finite windows here use this one extension of the nested ideal. -/
example (ha : CoherentAt k μ E T S p q ε A i τ)
    (hlt : τ < μ) (hn : τ ∉ range (horizontalRow k 0)) :
    ∃ U, CutLaw (T ∩ A) i U ∧ ∀ a, WindowExits k U i p q τ a := by
  obtain ⟨_,_,hp,_,_,hx⟩ := ha
  obtain ⟨U,hu,hl⟩ := exists_ultrafilterDual_ideal_extending _ hp
  obtain ⟨hU,_,_,he⟩ := hx U hu hl
  exact ⟨U,hU,(he hlt hn).2⟩

end CoherentJumpExample

section ReflectedRowExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C : Set (Point δ)} {i j : Point δ} {d : ℕ} {B : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : Ideal (Point δ)}

/-- A single law also witnesses all separate late-row exits. -/
example (hk : ∀ j, ℵ₀ ≤ k j) (hl : CutLaw C i U)
    (h : FullRowsOn k U i d τ) : FullRowExit k C i d :=
  h.escapes hk hl

/-- Any represented terminal label below μ captures this anchor. -/
example (ha : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hl : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) : (j,0) ∈ B τ :=
  ha.terminal hk hw hB hC hu hl (terminal_generator_large hk hp hB hu.ultra ht)

end ReflectedRowExample

section SharpTerminalExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {R T : Set (Point δ)} {i : Point δ} {B : Cardinal.{w} → Set (Point δ × ℕ)}
  {U V : Ideal (Point δ)}

/-- A short terminal value on the refined trace cannot be missing. -/
example (h : SharpDefects k μ B R T) (hu : CutLaw T i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (PCF.length τ))
    (hl : τ < μ) (hs : τ ≤ omegaSquareStep (k i)) :
    τ ∈ range (horizontalRow k 0) := by
  by_contra hn
  exact hs.not_gt (h _ _ _ hu ⟨hl,hn,ht⟩).1

example (h : SharpDefects k μ B R T) (hu : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (m : ℕ) :
    ∃ V, CutLaw R i V ∧ BlockRowsBelow k i τ m V := by
  by_contra hn
  apply hu.ultra.1.not_eventually_false
  apply U.eventually_mono ((h _ _ _ hu ht).2 m)
  rintro _ ⟨W,hw,_,hx⟩
  exact hn ⟨W,hw,hx⟩

end SharpTerminalExample

section TerminalPanelExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {R : Set (Point δ)} {i : Point δ} {B : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : Ideal (Point δ)} {V : Point δ → Ideal (Point δ)} {b : Point δ → Cardinal.{w}}

example (h : ExactPanel k μ B R i U τ V b)
    (hu : U.IsUltrafilterDual) :
    CutLaw R i (U.fubini V) ∧
    HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (PCF.length τ) :=
  ⟨h.join hu,h.joint_value⟩

/-- If no later cut with the prescribed bound exists, the original
value occurs on almost all inner laws of one fixed family. -/
example (h : PanelAt k μ B R i U τ)
    (hn : ∀ l, i < l → omegaSquareStep (k i) ≤ k l → τ ≤ k l) :
    ∃ W : Point δ → Ideal (Point δ), ∀ m : ℕ,
      U.Eventually fun j => HasTrueCofinality (frame (horizontalRow k 0) (W j)) (PCF.length τ) ∧
        BlockRowsBelow k i τ m (W j) := by
  obtain ⟨W,c,hx,he⟩ := h
  refine ⟨W,?_⟩
  rcases he with he|⟨_,l,hp⟩
  · exact hx.constant_rows he
  exact False.elim (hp.bounds.2.not_ge (hn l hp.later hp.bounds.1))

end TerminalPanelExample

section TerminalTailPacketExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {R : Set (Point δ)} {i : Point δ} {B : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : Ideal (Point δ)}

example (h : TailPacketsAt k μ B R i U τ) :
    ∃ l, i < l ∧ Order.cof (Iio l) = ℵ₀ ∧ omegaSquareStep (k i) ≤ k l ∧
      k l < τ ∧ τ ≤ pseudopower (k l) := by
  obtain ⟨_,_,_,l,_,hr,_⟩ := h
  exact ⟨l,hr.later,hr.cofinality,hr.bounds⟩

/-- An actual source-tail witness, not just membership in a spectrum. -/
example (h : TailPacketsAt k μ B R i U τ) :
    ∃ l, i < l ∧ ∀ ξ < k l, ∀ m : ℕ, ∃ n ≥ m, ∃ j < l, ξ < k j ∧
      ∃ W, CutLaw R i W ∧ HasTrueCofinality (frame (pairedRow k (fun _ => n)) W)
        (PCF.length (finStep (k j) (n+1))) := by
  obtain ⟨_,hg,_,l,_,hr,_⟩ := h
  refine ⟨l,hr.later,fun ξ hξ m => ?_⟩
  obtain ⟨a,ha⟩ := hr.true_hits hg _ hξ
  obtain ⟨n,hn,hle⟩ := hr.persistent.1 (max a m)
  obtain ⟨j,hj,hk,_,hv⟩ := ha n hn (max_le_iff.mp hle).1
  exact ⟨n,(max_le_iff.mp hle).2,j,hj,hk,hv⟩

end TerminalTailPacketExample

section CountablePanelLiftExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {T R : Set (Point δ)} {i : Point δ}

/-- A single countable list, one map selected before all source laws. -/
example (h : UniformAtlas k μ B R T i τ) :
    ∃ Y : Set (Point δ), Y.Countable ∧ ∃ g, (∀ j ∈ T ∩ Iio i, g j ∈ Y) ∧
      ∀ U, CutLaw T i U → TerminalDefect k μ U τ → CountableProjection k μ i U τ g := by
  obtain ⟨F,hF,_,ha⟩ := h
  obtain ⟨a,hw⟩ := hF.select
  obtain ⟨g,hg,_⟩ := hw a (fun _ _ => le_rfl)
  exact ⟨_,hF.countable,g,fun _ hj => (hg _ hj).1,ha g hg⟩

/-- Any legal post-threshold floor schedule still admits simultaneous projections. -/
example (h : UniformAtlas k μ B R T i τ) :
    ∃ F : ℕ → Set (Point δ), (∀ d, (F d).Finite) ∧ ∃ a : Point δ → ℕ,
      ∀ r : Point δ → ℕ, (∀ j ∈ T ∩ Iio i, a j ≤ r j) →
        ∃ g, (∀ j ∈ T ∩ Iio i, g j ∈ F (r j)) ∧
          ∀ U, CutLaw T i U → TerminalDefect k μ U τ → CountableProjection k μ i U τ g := by
  obtain ⟨F,hF,_,ha⟩ := h
  obtain ⟨a,hw⟩ := hF.select
  refine ⟨F,fun d => (hF.cover d).finite,a,fun r hr => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hw r hr
  exact ⟨g,hg',ha g hg⟩

end CountablePanelLiftExample

section GuardedTerminalLiftExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {R : Set (Point δ)} {i l : Point δ}
  {q : ℕ → ℕ} {G : ℕ → Set (Point δ)} {Z : Set ℕ}

/-- One outer lift works for every simultaneous choice of the guarded entries. -/
example (h : GuardedEdge k B R i τ q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : PcfProject.Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually Z)
    (htail : ∀ m, J.Eventually fun n => m ≤ n) :
    ∃ H : PcfProject.Ideal (Point δ × ℕ),
      (∀ S : Set ℕ, H.Eventually (packetIndex G S) ↔ J.Eventually S) ∧
      ∀ W, GuardedReadout k B R i q G W →
        AtTail (horizontalRow k 0) R i τ ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) := by
  obtain ⟨H,_,hs,_,_,_,hw⟩ := h.lift hk hp hd he htail
  refine ⟨H,hs,fun W hW => ?_⟩
  obtain ⟨hl,hv⟩ := hw W hW
  exact ⟨⟨_,hl,hv⟩,hv⟩

/-- No single inner law is required to have maximal terminal value. -/
example (h : GuardedEdge k B R i τ q G l Z)
    {H : PcfProject.Ideal (Point δ × ℕ)} (hu : H.IsUltrafilterDual)
    (hs : H.Eventually (packetIndex G univ))
    (hv : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    ∃ c : Point δ × ℕ → Cardinal.{w},
      (∀ x, AtTail (horizontalRow k 0) R i (c x) ∧ c x ≤ τ) ∧
      HasTrueCofinality (frame c H) (length τ) := by
  obtain ⟨W,hW⟩ := h.witnesses
  obtain ⟨c,hc,hf⟩ := h.test W hW
  exact ⟨c,fun x => ⟨⟨_,hW.law x,(hc x).1⟩,(hc x).2.1⟩,(hf H hu hs hv).2.2⟩

end GuardedTerminalLiftExample

section TerminalFloorDichotomyExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {R : Set (Point δ)} {i : Point δ}
  {d : ℕ} {G : ℕ → Set (Point δ)}

/-- The fixed floor carries a mixed value strictly above every late pure section. -/
example (h : FixedFloorEdge k μ B R d) (hR : IsClub R) :
    ∃ i ∈ R, ∃ τ < μ, OnSupport (rowArray k) (addressSlab k B R i d) τ ∧
      ∃ a ≥ d, ∃ W : Point δ × ℕ → PcfProject.Ideal (Point δ), StrictSections k W τ a := by
  obtain ⟨j,hj,_,σ,_,ht,hs,_,_,_,he,a,ha,hv⟩ := h R Subset.rfl hR
  obtain ⟨W,hW⟩ := he.witnesses
  exact ⟨j,hj,σ,ht.below,hs,a,ha,W,hv W hW⟩

/-- The other branch allows deleting all late addresses with any bounded-floor alternative. -/
example (h : AllSlabsLow k B R i τ)
    (hp : FiniteRowPacket k (R ∩ Iio i) τ G) (S : Set ℕ) (hs : IsCofinal S) :
    ∀ d, OnSupport (rowArray k) (packetIndex G S \ addressSlab k B R i d) τ :=
  h.delete (hp.2.2.2 _ hs)

end TerminalFloorDichotomyExample

section RightmostFloorLiftExample
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {R : Set (Point δ)}
  {i l α β : Point δ} {G : ℕ → Set (Point δ)} {q : ℕ → ℕ} {Z : Set ℕ}

/-- One cap for all bounded-floor terminal images, not merely some chosen countable rows. -/
example (h : LastFloorCut k μ B R i τ β) :
    AtTail (horizontalRow k 0) (floorImage k B R i) β τ ∧
    ¬ OnSupport (horizontalRow k 0) (floorImage k B R i ∩ Ici β) τ :=
  ⟨h.attained,h.full.inactive⟩

/-- A prescribed free height law forces a receiver below this cap. -/
example (h : BoundedGuardedEdge k μ B R i τ β q G l Z)
    (hg : StrictMono k) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : PcfProject.Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually Z)
    (ht : ∀ m, J.Eventually fun n => m ≤ n) :
    l ≤ β ∧ (l = β ∨ omegaSquareStep (k l) ≤ k β) := by
  obtain ⟨_,_,_,_,_,_,hv⟩ := h.joint_lift hk hp hd he ht
  obtain ⟨W,hW⟩ := h.witnesses
  obtain ⟨_,_,_,a,_,ha⟩ := hv W hW
  refine ⟨ha.bounds.1.trans ha.bounds.2.1,?_⟩
  rcases ha.left with rfl|h₁
  · exact ha.right
  exact Or.inr (h₁.trans (hg.monotone ha.bounds.2.1))

end RightmostFloorLiftExample

section UniformFloorEscapeExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {R : Set (Point δ)} {i α : Point δ}
  {V : Point δ → PcfProject.Ideal (Point δ)} {g : Point δ → Point δ}
  {x : ℕ → Point δ} {a : ℕ → ℕ}

/-- Even the entire earlier mixed slab omits this one law's late pure values. -/
example (h : EscapeLine k B R i τ α V g x a) (m : ℕ) :
    ∃ p, ∀ n ≥ p, ∃ ν, AtTail (pairedRow k (fun _ => n)) R i ν ∧
      ¬ OnSupport (rowArray k) (addressSlab k B R i (a m)) ν := by
  obtain ⟨p,hp⟩ := (h.step m).rows
  refine ⟨p,fun n hn => ?_⟩
  obtain ⟨_,_,_,hv,he⟩ := hp n hn
  exact ⟨_,⟨_,(h.step m).law.enlarge (fun _ hx => hx.1),hv⟩,he⟩

/-- Any larger source trace still admits no bounded width along cofinally many heights. -/
example (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (E : Set (Point δ)) (he : R ⊆ E) :
    ¬ ThinPureRows k E i (k α) := h.not_thin hk he le_rfl

end UniformFloorEscapeExample

section PanelExchangeExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {U : PcfProject.Ideal (Point δ)} {V : Point δ → PcfProject.Ideal (Point δ)}
  {b c : Point δ → Cardinal.{w}} {s : Point δ → ULift.{w} ℕ → Cardinal.{w}}
  {J : Point δ → PcfProject.Ideal (ULift.{w} ℕ)} {L : PcfProject.Ideal (ULift.{w} ℕ)}

/-- Exchange the last two laws, keeping the same outside law and true value. -/
example (h : JointOrders k U τ V b s J c) {ν : Cardinal.{w}}
    (ht : HasTrueCofinality
      (frame (rowArray k) (U.fubini fun j => sitesOutside (V j) (J j))) (length ν)) :
    HasTrueCofinality
      (frame (rowArray k) (U.fubini fun j => heightsOutside (V j) (J j))) (length ν) :=
  unique_tcf _ h.before ht ▸ h.after

/-- On selected narrow rows a genuine terminal law also realizes the height profile. -/
example (i : Point δ) (h : SameInnerOrder k τ (V i) L (s i))
    {ν : Cardinal.{w}} (ht : HasTrueCofinality (frame (s i) L) (length ν)) :
    HasTrueCofinality (frame (horizontalRow k 0) (V i)) (length ν) :=
  unique_tcf _ h.2.1 ht ▸ h.1

end PanelExchangeExample

section NarrowPanelExample
open PCF PcfProject
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {R : Set (Point δ)} {i : Point δ}
  {F : Set Cardinal.{w}} {Z : Set ℕ} {W : PcfProject.Ideal (Point δ)}
  {a : ULift.{w} ℕ → Cardinal.{w}}

/-- The whole surviving band, not only an ultrafilter product. -/
example (h : PurifiedBand k B R i τ F Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ha : SurvivesBand k B R i τ F a) :
    HasTrueCofinality (frame (rowArray k) (bandIdeal k B R i τ F Z)) (length τ) :=
  (h.trace hk hp hB (ha.proper h.cofinal)).2 rfl

/-- The height set was selected before taking individual inner laws. -/
example (h : CommonCleanTrace k B R i τ F Z W a) :
    HasTrueCofinality (frame a (heightFr Z)) (length τ) := h.2.2.1.2 rfl

end NarrowPanelExample

section InnerOrderExample
open PCF PcfProject
universe w
variable {δ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {Z Y : Set ℕ} {W : PcfProject.Ideal (Point δ)}
  {a : ULift.{w} ℕ → Cardinal.{w}}
  {s : Point δ → ULift.{w} ℕ → Cardinal.{w}}
  {x : ℕ → Point δ} {q : ℕ → Cardinal.{w}}

/-- The stable alternative fixes the value even on further traces. -/
example (h : StableInner k τ Z W a) (hy : Y ⊆ Z) (ht : HeightHit a Y ν) :
    ν = τ := h.rigid hy ht

/-- The rising alternative forces eventual finite injectivity on the same trace. -/
example (hr : ∀ j n, (s j n).IsRegular) (hm : StrictMono q)
    (h : ∀ n, SpectralTrace (s (x n)) (heightFr Y) (q n) (q n)) :
    ∃ d, ∀ m ≥ d, m ∈ Y → Function.Injective (fun p : Fin 4 => s (x p.val) ⟨m⟩) :=
  height_trace_injective hr hm h 4

end InnerOrderExample

section StablePanelExamples
open PCF PcfProject
universe w
variable {δ μ τ ρ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {Y : ℕ → Set (Point δ)} {U W : PcfProject.Ideal (Point δ)} {n : ℕ}

/-- The very same row value below the cutoff, not just its cap. -/
example (h : SameCappedValue k μ n U W) (hr : ρ < μ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ρ))
    (hk : ∀ i, ℵ₀ ≤ k i) (hw : W.IsUltrafilterDual) :
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ρ) := by
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun i => rowArray_regular hk (i,n+1)) hw
  have he := h ρ ν ht hv
  rw [min_eq_right hr.le] at he
  have hl : ν ≤ μ := le_of_not_gt fun hu =>
    hr.ne (he.trans (min_eq_left hu.le))
  exact (he.trans (min_eq_right hl)).symm ▸ hv

/-- Deep panels exist before choosing a test. -/
example (h : StablePanelLaw k μ B Y i τ U) (l : ℕ) :
    ∃ V b, ExactPanel k μ B (Y l) i U τ V b := h.panels l

end StablePanelExamples

section FloorSaturationExamples
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i j : Point δ}
  {Y : ℕ → Set (Point δ)} {U W : PcfProject.Ideal (Point δ)}
  {n a d l m : ℕ} {g : ℕ → Point δ}

/-- On this one law, the original positive finite row reads a genuine lower label. -/
example (h : FloorProfileWitness k μ B Y d i τ U a g) (hn : a ≤ n) :
    ∃ ρ < τ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ρ) :=
  ⟨_,h.strict n hn,h.read n hn⟩

/-- The bound applies to any anchored law at a deeper level. -/
example (h : DeepAnchorBound k μ B Y i j m n ν) (hl : m ≤ l)
    (hw : CutLaw (Y l) i W) (ha : RowAnchor μ B j W) :
    W.Eventually fun t => (t,n+1) ∈ B ν := (h l hl W hw ha).1

end FloorSaturationExamples

section UniversalKernelExamples
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i j : Point δ}
  {Y : ℕ → Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)} {n a d m : ℕ} {g : ℕ → Point δ}

/-- A single kernel retains all below-cutoff readings through any finite
number of steps; its incoming saturated law can be chosen afterwards. -/
example (h : StationaryKernelWitness k μ B Y i V)
    (hu : SaturatedPanelLaw k μ B Y i τ U)
    (hl : ν < μ) (hr : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    ReadsRowValue k n ν (panelOrbit V U m) V :=
  (h.universal U τ hu).exact_read m n ν hl hr

/-- Every fixed row survives at every finite iteration. -/
example (hv : KernelOrbit k μ B Y i τ U V)
    (h : FloorProfileWitness k μ B Y d i τ U a g) (hn : a ≤ n) :
    ReadsRowValue k n (finStep (k (g n)) (n+1)) (panelOrbit V U m) V :=
  hv.exact_read m n _ ((h.strict n hn).trans h.defect.below) (h.read n hn)

end UniversalKernelExamples

section SiteScheduleExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i j : Point δ}
  {Y : ℕ → Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)}
  {J : Point δ → ℕ → Point δ → PcfProject.Ideal (Point δ)} {M : Point δ → ℕ}

/-- The durations and kernels both depend on the emitting site. -/
example (h : SiteScheduleWitness k μ B Y i τ U V)
    (hk : ∀ j m, UniversalAnchorKernel μ B Y i (J j m)) :
    TerminalDefect k μ (U.fubini (scheduledReturn V J M)) τ :=
  h.returned J hk M

/-- On one conull set, even the sequence of kernels can be chosen later. -/
example (h : SiteScheduleWitness k μ B Y i τ U V) :
    U.Eventually fun j => ∀ H : ℕ → Point δ → PcfProject.Ideal (Point δ),
      (∀ m, UniversalAnchorKernel μ B Y i (H m)) → ∀ m, ∀ n : ℕ, ∀ γ < μ,
      ((anchorWalk H (V j) m).Eventually fun t => (t,n) ∈ B γ) ↔
        ((V j).Eventually fun t => (t,n) ∈ B γ) :=
  U.eventually_mono h.emission.emit fun _ hj _ hh m n _ hγ => hj.walk_hits hh m n hγ

end SiteScheduleExamples

section DecodedScreenExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {Y : ℕ → Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)}
  {J : Point δ → ℕ → Point δ → PcfProject.Ideal (Point δ)} {M : Point δ → ℕ}
  {F : Finset Cardinal.{w}} {d : ℕ}

/-- One and the same genuine graph value before and after a site schedule. -/
example (h : ScreenGraphMenu k μ B Y i U V τ F d)
    (hk : ∀ j m, UniversalAnchorKernel μ B Y i (J j m)) :
    ∃ ν ≤ τ, ν ∉ F ∧
      HasTrueCofinality (frame (pairedRow k (screenHeight B F d)) (U.fubini V)) (length ν) ∧
      HasTrueCofinality (frame (pairedRow k (screenHeight B F d))
        (U.fubini (scheduledReturn V J M))) (length ν) := by
  obtain ⟨ν,hl,hn,hv⟩ := h.avoid
  exact ⟨ν,hl,hn,hv.initial,hv.stable J hk M⟩

/-- The successor recoding is still read at the receiving site. -/
example (h : ScreenGraphMenu k μ B Y i U V τ F d) :
    ∃ ν ≤ τ, ScheduledGraphValue k μ B Y i U V (Nat.succ ∘ screenHeight B F d) ν :=
  h.recode Nat.succ (fun _ hn => Nat.le.step hn)

end DecodedScreenExamples

section SmallScreenProductExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {Y : ℕ → Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)}
  {X : Type w} {G : X → Finset Cardinal.{w}} {L : PcfProject.Ideal X}
  {v : X → Cardinal.{w}} {F : Finset Cardinal.{w}} {H : Finset Cardinal.{w} → ℕ}

/-- The outer sum is strictly shorter than the ambient cofinality. -/
example (h : ReturnedHeightFamily k μ B Y i U V τ F H G v L) (hu : ℵ₀ < δ) :
    #X < δ ∧ HasTrueCofinality (frame v L) (length τ) := ⟨h.size_lt hu,h.outer⟩

/-- Walks need not be uniform in the screen index. -/
example (h : ReturnedHeightFamily k μ B Y i U V τ F H G v L)
    (J : X → Point δ → ℕ → Point δ → PcfProject.Ideal (Point δ))
    (hj : ∀ x j m, UniversalAnchorKernel μ B Y i (J x j m))
    (M : X → Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (scheduledScreenSum B U V G (H ∘ G) L J M)) (length τ) :=
  h.returned J hj M

end SmallScreenProductExamples

section CommonScreenExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {B : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {Y : ℕ → Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)}
  {X Λ : Type w} {G : X → Finset Cardinal.{w}} {L : PcfProject.Ideal X}
  {v : Λ → X → Cardinal.{w}} {F : Finset Cardinal.{w}}
  {p : Λ → Finset Cardinal.{w} → Finset Cardinal.{w}}
  {H : Λ → Finset Cardinal.{w} → ℕ}

/-- The two programs need not keep the same actual screens,
but their values are both tested with precisely L. -/
example (h : JointScreenFamily k μ B Y i U V τ F p H G v L) (j l : Λ) :
    HasTrueCofinality (frame (v j) L) (length τ) ∧
    HasTrueCofinality (frame (v l) L) (length τ) :=
  ⟨(h.run j).outer,(h.run l).outer⟩

/-- Simultaneously realize every fixed finite floor increment. -/
example (h : SiteScheduleWitness k μ B Y i τ U V) {d : ℕ}
    (hy : TracePlateau k μ B (Y 0) d)
    (hu : ℵ₀ < δ) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : JechSystem (rowArray k) B) (hf : ∀ γ ∈ F, γ < τ) :
    ∃ (Z : Type w) (D : PcfProject.Ideal Z) (q : ULift.{w} ℕ → Z → Cardinal.{w}),
      D.IsUltrafilterDual ∧ ∀ n, HasTrueCofinality (frame (q n) D) (length τ) := by
  have hs : #(ULift.{w} ℕ) ≤ max ℵ₀ #(Iio i) := by simp
  obtain ⟨Z,_,q,D,ha⟩ := h.common_screens (p := fun _ => id)
    (H₁ := fun n : ULift.{w} ℕ => fun _ => d+n.down)
    hy hu hk hp hw hb hf hs (fun _ => ScreenProgram.constant_row (Nat.le_add_right _ _))
  exact ⟨Z,D,q,ha.ultra,fun n => (ha.run n).outer⟩
end CommonScreenExamples

section RecurrentTerminalPrefixExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {i j : Point δ}
  {E Q T S : Set (Point δ)} {V : Point δ → PcfProject.Ideal (Point δ)}

/-- The very same readings work on a chosen cofinal subfamily. -/
example (h : RecurrentPrefixTower k μ G E Q T V b) (hs : S ⊆ T)
    (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i)) :=
  h.restrict hs hi

/-- Missing labels at different cuts are interleaved with the original bases,
not merely listed in a second auxiliary spectrum. -/
example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hi : i ∈ T) (hj : j ∈ T) (hlt : i < j) (hn : b i ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < b i ∧ b i < k j ∧ G (b i) ⊆ G (b j) :=
  ⟨h.sharp i hi hn,h.interleaved i hi j hj hlt,h.nested j hj i hi hlt.le⟩
end RecurrentTerminalPrefixExamples

section ExactTowerSpectrumExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {E Q T S : Set (Point δ)} {V : Point δ → PcfProject.Ideal (Point δ)}
  {g : Point δ → Point δ} {U : PcfProject.Ideal (Point δ)}

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hS : S ⊆ T) (hl : τ < μ) (ht : OnSupport b S τ) :
    τ ∈ b '' (S ∪ StrictLimitPoints S) :=
  (h.spectrum hk hp hG hq hg he hS hl).mp ht

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (p : TowerAddresses k b T S g) (hc : CutLaw (g '' S) i U) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length (b i)) :=
  p.terminal h hk hp hG hq hc
end ExactTowerSpectrumExamples

section CommonPeakExamples
open PCF PcfProject
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {S A X : Set (Point δ)} {i : Point δ}
  {d : ℕ} {p : ℕ → ℕ} {U : PcfProject.Ideal (Point δ)}

example (h : CommonPeakRows k S A d p) (hi : i ∈ A) (n : ℕ) (hu : CutLaw A i U) :
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U)
      (length (finStep (k i) (p n + 1))) :=
  h.fixed i hi n U hu

example (h : CommonPeakRows k S A d p) (hi : i ∈ A) (n : ℕ) (hx : X ⊆ A)
    (hl : i ∈ StrictLimitPoints X) :
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (X ∩ Iio i) i hl.1))
      (length (finStep (k i) (p n + 1))) :=
  h.bounded i hi n X hx hl
end CommonPeakExamples

section OriginalPeakProductExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {H A : Set (Point δ)} {p : ℕ → ℕ} {x : ℕ → Point δ}
  {L : PcfProject.Ideal (ULift.{w} ℕ)}

example (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ℕ) (hs : A ⊆ H) (ha : i ∈ StrictLimitPoints A) :
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (A ∩ Iio i) i ha.1))
      (length (finStep (k (x n)) (p n+1))) :=
  h.bounded hk hp n hs ha

example (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hf : FreeHeights L) :
    HasTrueCofinality (frame (peakValues k p x) L) (length τ) :=
  h.height hk hp hw hf
end OriginalPeakProductExamples

section OriginalMeshExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {i : Point δ}
  {H X : Set (Point δ)} {p : ℕ → ℕ} {x : ℕ → Point δ}
  {z : Point δ → ℕ → Point δ × ℕ}

example (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) :
    HasTrueCofinality (frame (fun q : Point δ × ℕ => rowArray k (z q.1 q.2))
      (rowRectangle (cutWindow (X ∩ Iio i) i hX.1))) (length τ) :=
  h.mesh_rectangle hk hp hw hz hX

example (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) (n : ℕ) :
    HasTrueCofinality (frame (fun j => rowArray k (z j n))
      (cutWindow (X ∩ Iio i) i hX.1)) (length (finStep (k (x n)) (p n+1))) :=
  h.mesh_column hk hp hz hX n

end OriginalMeshExamples

section PeakColourExamples
open PCF PcfProject
universe w
variable {δ μ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {t : Point δ}
  {H C : Set (Point δ)} {p : ℕ → ℕ} {n : ℕ}

example (h : PeakGeneratorGrid k μ G H p)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hr : ∀ m, ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m))) :
    ∃ t, PeakSeparation k G C H p t :=
  h.separate hm hd hu hk hb hg hc hr

example (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (rowArray k) {q | q.1 ∈ C ∧ t < q.1 ∧ (q.2 = 0 ∨ p n+1 < q.2)} ν :=
  hs.mixed h hd hk hp hw hg hv ho

end PeakColourExamples

section SameLawPeakExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {H X : Set (Point δ)} {p : ℕ → ℕ} {Z : Set ℕ}
  {U : PcfProject.Ideal (Point δ)} {f : Point δ → ℕ}

example (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hu : U.IsProper) (he : U.Eventually H) (hd : HeightDiverges U f) :
    HasTrueCofinality (frame (pairedRow k (p ∘ f)) U) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) :=
  h.divergent_graph hk hp hw hu he hd

example (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hX : X ⊆ H) (hZ : IsCofinal Z) :
    OnSupport (peakTable k p) (X ×ˢ Z) τ ↔
      (∃ n ∈ Z, OnSupport (pairedRow k (fun _ => p n)) X τ) ∨
        OnSupport (horizontalRow k 0) X τ :=
  h.rectangle_spectrum hk hp hw hX hZ

end SameLawPeakExamples

section PeakBoundaryExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {H C : Set (Point δ)} {p : ℕ → ℕ} {R : Set (Point δ × ℕ)}
  {t : Point δ}

example (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ q ∈ R, q.1 ∈ H) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      ∀ a, OnSupport (horizontalRow k 0) (peakProjection R a) τ :=
  h.boundary hk hp hw hr

example (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hr : ∀ q ∈ R, q.1 ∈ H ∩ (C ∩ Ioi t)) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      OnSupport (peakTable k p) R τ ∧ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ :=
  hs.boundary_iff h hd hk hp hw hg hv hr

end PeakBoundaryExamples

section ObservedColumnExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {S X L : Set (Point δ)} {d n : ℕ}

example (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    ∃ D, ObservedSchedule k S X D n :=
  h.schedule hd hu hk hp hg hc hx

example (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : IsClub L) :
    ∃ t, ∀ j ∈ X, t < j → CapturedByPeak k G (S ∩ L) (observedPalette k S X n) n j :=
  h.capture hd hu hk hp hg hc he

end ObservedColumnExamples

section ObserverEnvelopeExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {E S H : Set (Point δ)}
  {d : ℕ} {i t : Point δ} {p : ℕ → ℕ} {x : ℕ → Point δ}

example (h : ObserverCut k μ G E S H d t i τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ p x, ObservedEnvelope k μ G E S H d i τ p x :=
  h.envelope hu hk hg hc

example (h : ObservedEnvelope k μ G E S H d i τ p x)
    (r : ℕ) (ν : Cardinal.{w})
    (hv : OnSupport (pairedRow k (fun _ => d+r+1)) (terminalFloor k G E (d+r+1) ∩ Iio i) ν) :
    ν ≤ finStep (k (x r)) (p r+1) :=
  (h.maximum r).maximum ν hv

end ObserverEnvelopeExamples

section PersistentObserverExamples
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {E S H Y M : Set (Point δ)}
  {d n m : ℕ} {i t : Point δ} {U : PcfProject.Ideal (Point δ)}

example (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : Y ⊆ observerCell k G E S H n m) (hY : IsCofinal Y) :
    ObservedPeak k S Y n m :=
  h.persistent hd hu hk hp hg hc hn hm hy hY

example (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hM : ∀ l ∈ M, GatesBelow k G H l) (hi : i ∈ M)
    (hU : CutLaw (H ∩ M) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    CellMaximum k (observerCell k G E S H n m) n i ν :=
  h.cell_maximum hk hp hn hm hM hi hU ht

end PersistentObserverExamples

section EligibleTopExamples
open PCF PcfProject
universe w
variable {δ μ τ ν : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {E S H : Set (Point δ)}
  {d n m : ℕ} {I : Type w} {K : PcfProject.Ideal I} {e : I → Point δ} {v : I → ℕ}

example (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : IsCofinal {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν}) :
    ∀ j ∈ observerCell k G E S H n m, (j,n+1) ∈ G ν :=
  h.cell_total hd hu hk hp hg hc hn hm hy

example (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : ObserverValue G H τ) (hs : ∀ y, #I < rowArray k y)
    (hK : K.IsProper) (he : K.Eventually fun t => e t ∈ terminalFloor k G E (v t))
    (hco : ∀ j, K.Eventually fun t => j < e t) (hv : HeightDiverges K v) :
    HasTrueCofinality (frame (fun t => finStep (k (e t)) (v t+1)) K) (length τ) :=
  h.top_raw hd hu hk hp hg hc hw ht hs hK he hco hv

end EligibleTopExamples

section TowerNonreflectionExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {E Q T S : Set (Point δ)}
  {i : Point δ} {V : Point δ → PcfProject.Ideal (Point δ)}

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hs : S ⊆ T) (href : ReflectsAt S i)
    (hcap : ∀ j ∈ S, b j ≤ horizontalRow k 0 j) : b i ≤ horizontalRow k 0 i :=
  h.reflected_bound NormalHeight.base.block.succ hu hp hg hc hi hs href hcap

example (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T →
      omegaSquareStep (k j.val) < b j.val ∧ horizontalRow k 0 j.val < b j.val :=
  h.missed_reflection hu hp hg hc hi ht hm

end TowerNonreflectionExamples

section TerminalLawSplitExamples
open PCF PcfProject
universe w
variable {δ μ τ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i : Point δ} {E Q T C : Set (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}

example {D : Set (Iio i)} (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    {U : PcfProject.Ideal (Point δ)} (hU : CutLaw (cutSlice C i D) i U) (v : Point δ → ℕ) :
    HasTrueCofinality (frame (fun j => horizontalRow k (v j) j) U) (length τ) ↔
      HasTrueCofinality (frame (fun j => horizontalRow k (v j) i) U) (length τ) :=
  p.transport h (PeakReadings.point_size h.aleph h.size) hU.ultra.1 (e := id)
    (U.eventually_mono hU.sites fun _ hj => hj.1) hU.finalSeg v τ

example (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hq : Q ⊆ E) (hs : T ⊆ C)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : ReflectsAt T i)
    (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ U, CutLaw T i U ∧ TerminalLawPair k b G Q i V U := by
  obtain ⟨D,_,href,hsplit⟩ := q.terminal_law_split h hq hs hi ht hm
  obtain ⟨U,hU⟩ := prefix_cut_exists (initial_acc (one_lt_aleph0.trans hi)
    (stationary_isCofinal href))
  exact ⟨U,hU.enlarge inter_subset_left,hsplit _ hU⟩

end TerminalLawSplitExamples

section StationaryGapLawsExamples
open PCF PcfProject
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i : Point δ} {E Q T S C : Set (Point δ)} {g : Point δ → Point δ}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}

example (hx : SplitAtGap k b G C Q T S g V i) :
    ∃ U : PcfProject.Ideal (Point δ), CutLaw S i U ∧
      HasTrueCofinality (frame (horizontalRow k 0) U) (length (horizontalRow k 0 i)) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length (b i)) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length (b i)) := by
  obtain ⟨_,_,hi,_,_,href,hpair⟩ := hx
  obtain ⟨U,hU⟩ := prefix_cut_exists (initial_acc (one_lt_aleph0.trans hi)
    (stationary_isCofinal href))
  have p := hpair _ hU
  exact ⟨U,hU.enlarge inter_subset_left,p.pure 0,p.same,p.lifted⟩

example (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hq : Q ⊆ E) (ht : T ⊆ C)
    (hn : ¬ PcfProject.Stationary {i ∈ T | Order.cof (Iio i) = ℵ₀ ∧
      b i ∉ range (horizontalRow k 0)}) :
    ∃ S g, PcfProject.Stationary S ∧ StrictMonoOn g S ∧ Disjoint (g '' S) T ∧
      PcfProject.Stationary {i | SplitAtGap k b G C Q T S g V i} := by
  obtain ⟨S,g,hS,p,hg,hh⟩ := (q.stationary_gap_laws h hd hq ht).resolve_left hn
  exact ⟨S,g,hS,p.toTowerAddresses.strict,hg,hh⟩

end StationaryGapLawsExamples

section RawFamilyEscapeExamples
open PCF PcfProject Set
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i j : Point δ} {E Q T S C X : Set (Point δ)} {g : Point δ → Point δ}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : PcfProject.Ideal (Point δ)} {n d : ℕ} {D : Set (Iio i)}

example (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E) (hj : j ∈ cutSlice C i D) (ht : j ∈ T)
    (hU : CutLaw X j U) :
    ∃ ν, horizontalRow k 0 j < ν ∧ ν ≤ b j ∧
      HasTrueCofinality (frame (horizontalRow k 0) U) (length ν) := by
  obtain ⟨ν,_,hl,hu,hv⟩ := p.select q h f hX (Or.inr hj) ht hU
    (v := fun _ => 0) (fun _ _ => Or.inl rfl)
  exact ⟨ν,hl,hu,hv⟩

example (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E) (hc : X ⊆ C)
    (a : GapAddresses k b T S g) (hs : j ∈ S) (hj : j ∈ cutSlice C i D)
    (hU : CutLaw X j U) (hd : d ≤ n) (hn : 0 < n) :
    ∃ t, j < t ∧ omegaStep (k j) ≤ k t ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k t) (n+1))) := by
  obtain ⟨t,hj',hm,_,_,_,hv⟩ := p.gap_row q h f hX hc a hs hj hU hd hn
  exact ⟨t,hj',hm,hv⟩

end RawFamilyEscapeExamples

section CommonRawLawsExamples
open PCF PcfProject Set
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i j : Point δ} {E Q T C Y : Set (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {U : PcfProject.Ideal (Point δ)} {z : Point δ → ℕ} {P : Finset Cardinal.{w}}

example (p : FullCarrierAt k b T Y z P i V) (hu : CutLaw T i U) :
    HasTrueCofinality (frame (horizontalRow k 0) (V i)) (length (b i)) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length (b i)) ∧
      ∃ ν, horizontalRow k 0 i < ν ∧ ν ≤ b i ∧ ν ∉ P ∧
        HasTrueCofinality (frame (fun l => horizontalRow k (z l+1) l) (U.fubini V)) (length ν) := by
  obtain ⟨ν,_,hl,hu',hn,ht⟩ := (p.2 _ hu).select (fun l => z l+1)
    (fun _ _ => Or.inr (Nat.lt_succ_self _))
  exact ⟨p.1.terminal,(p.2 _ hu).terminal,ν,hl,hu',hn,ht⟩

example (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hh : horizontalRow k 0 i < b i) :
    ∃ Y z P, FullCarrierAt k b T Y z P i V ∧
      ∃ x < i, ∀ j ∈ T, x < j → CutLaw Y j (V j) := by
  obtain ⟨P,x,Y,z,_,_,hx,_,hp,ha,_⟩ := q.common_raw_laws h hq hi hh
    (R := ∅) (by simp)
  exact ⟨Y,z,P,hp,x,hx,fun _ hj => ha _ (q.active hj)⟩

end CommonRawLawsExamples

section TrueStationLawExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {i : Point δ} {E Q T C : Set (Point δ)}
  {V : Point δ → PcfProject.Ideal (Point δ)} {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {M : ℕ → Point δ → Prop} {β : ℕ → Cardinal.{w}}

example (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : DominantTrace k μ G E Q)
    (hi : i ∈ T) (hc : Q ⊆ C) (hw : Order.cof (Iio i) = ℵ₀)
    (hM : ∀ n, (V i).Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (horizontalRow k n) (V i)) (length (β n)))
    (hδ : δ = Order.succ ℵ₀) (he : ∀ ξ < μ, ∃ t, ξ < k t) :
    ∃ e c, StationRowLadder k Q i M (fun n _ => n) e c ∧
      c ≤ β ∧ ∀ n, β n < μ → c n = β n := by
  have a := q.table.active _ (q.active hi)
  have hb := unique_tcf _ (ht 0) a.value
  exact q.omega_one_ladder (s := id) (v := fun n _ => n) h hd hi hc Subset.rfl
    (fun _ _ => rfl) hb a.cut hw hM ht hδ he

example (p : StationAgreement k μ Q i M (fun n _ => n) β id) (hb : β 0 < μ) :
    ∃ e c, StationRowLadder k Q i M (fun n _ => n) e c ∧
      HasTrueCofinality (frame (horizontalRow k 0)
        ((PcfProject.Ideal.finiteSet ℕ).pushforward e)) (length (β 0)) :=
  p.terminal (fun _ => rfl) hb

end TrueStationLawExamples

section TerminalSquareSurvivalExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    {C : Set (Point δ)} {i : Point δ}
example (h : SquareTall k C i) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hi : ℵ₀ < Order.cof (Iio i)) :
    ∃ D : Set (Iio i), IsClub D ∧
      ∀ j ∈ D, j.val ∈ StrictLimitPoints C → SquareTall k C j.val :=
  h.local_club hu hk hg hc hi

example (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hC : IsClub C)
    (hs : PcfProject.Stationary {i | SquareTall k C i}) :
    PcfProject.Stationary {i | SquareTall k C i ∧ Order.cof (Iio i) = ℵ₀} :=
  stationary_countable_square hd hu hk hg hc hC hs
end TerminalSquareSurvivalExamples

section CountableTerminalCertificatesExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    {C : Set (Point δ)} {i : Point δ}
example (h : TerminalSquareCertificate k C i τ) :
    AtTail (horizontalRow k 0) C i τ ∧ τ ≤ pseudopower (k i) :=
  ⟨h.atTail,h.2.2.1⟩

example (h : SquareCompanion k μ C i τ) :
    τ ∉ range (horizontalRow k 0) ∧ τ < pseudopower (k i) := by
  obtain ⟨_,hm,_,_,_,_,p⟩ := h
  exact ⟨hm,p.higher.trans_le (p.width 0).2⟩
end CountableTerminalCertificatesExamples

section StrictBlockTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}} {S : Set (Point δ)}
  {i : Point δ} {a : ℕ} {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (p : StrictBlockLadder k S i a e c) :
    FullRowsOn k ((PcfProject.Ideal.finiteSet ℕ).pushforward e) i a (c 0) := p.full

example (p : StrictBlockLadder k S i a e c) :
    omegaStep (omegaStep (k i)) < pseudopower (k i) := p.strict_pp
end StrictBlockTransferExamples

section OrdinaryGapTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}} {S : Set (Point δ)}
  {i t : Point δ} {a : ℕ} {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (p : FirstGapLadder k μ S i t a e c) :
    omegaStep (k t) < pseudopower (k i) := p.strict_gap

example (p : FirstGapLadder k μ S i t a e c) (hk : ∀ j, ℵ₀ ≤ k j)
    (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hc : pseudopower (k i) ≤ horizontalRow k 0 t) :
    HasTrueCofinality (frame
      (fun z : Σ _ : ULift.{w} ℕ, Point δ => finStep (k z.2) (a+z.1.down+2))
      (sumIdeal (heightFr univ) (fun _ => (PcfProject.Ideal.finiteSet ℕ).pushforward e)))
      (PCF.length (c 0)) ∧
    HasTrueCofinality (frame
      (fun z : Σ _ : Point δ, ULift.{w} ℕ => finStep (k z.1) (a+z.2.down+2))
      (sumIdeal ((PcfProject.Ideal.finiteSet ℕ).pushforward e) (fun _ => heightFr univ)))
      (PCF.length (c 0)) := by
  have hf : (heightFr.{w} univ).IsProper := heightFr_proper fun n => ⟨n,trivial,le_rfl⟩
  have hj : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).IsProper :=
    PcfProject.Ideal.finiteSet_isProper.pushforward _
  have hfr (n : ℕ) : (heightFr.{w} univ).Eventually fun x => n ≤ x.down :=
    ⟨n,fun m hm _ hx => hx hm⟩
  exact p.two_orders hk hg ht hw (p.tight hc) (by simp) hf hfr hj (fun _ x => x)
    (fun _ => hj) (fun _ _ x => x) (fun _ => hf) (fun _ => hfr)
end OrdinaryGapTransferExamples

section GapMeshTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}} {S : Set (Point δ)}
  {i t : Point δ} {a : ℕ} {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (p : FirstGapLadder k μ S i t a e c) (z : GapMeshTransfer k i t a e (c 0))
    (hc : pseudopower (k i) ≤ horizontalRow k 0 t)
    (hl : omegaStep (k t) ≤ omegaSquareStep (k i)) :
    ∃ M N, ThickAxis M ∧ ThickAxis N ∧ (gapRectangle e a M N).IsProper ∧
      HasTrueCofinality (frame (rowArray k) (gapRectangle e a M N))
        (PCF.length (horizontalRow k 0 t)) := by
  obtain ⟨M,N,hM,hN,_,hs⟩ := z (fun _ => 0)
  have ht := p.tight hc
  have h := hs ht fun _ _ hg hh => (hg.not_ge (hh.le.trans hl)).elim
  exact ⟨M,N,hM,hN,gapRectangle.proper _ _ hM hN,ht ▸ h⟩
end GapMeshTransferExamples

section FirstGapRigidityExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {a : ℕ} {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (z : GapCutOmission k i t a e c) {U : PcfProject.Ideal (Point δ)}
    (hu : U.IsUltrafilterDual) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le U)
    (R : ℕ) :
    ∃ n ≥ R, ∃ r ≥ R,
      ∀ s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1)),
        RowScale ((PcfProject.Ideal.finiteSet ℕ).pushforward e) s →
        PcfProject.Stationary {β : Point (c (n+1)) | Order.cof (Iio β) = finStep (k t) (r+1) ∧
          ∃ g, ScaleCut ((PcfProject.Ideal.finiteSet ℕ).pushforward e) s β g ∧
            (∀ ρ < k i, ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Eventually
              fun j => ρ < (g j).cof) ∧ U.Eventually fun j => (g j).cof < k j} := by
  obtain ⟨n,hn,r,hr,p⟩ := z U hu he R
  exact ⟨n,hn,r,hr,p.original⟩
end FirstGapRigidityExamples

section SlopeTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ χ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {C S : Set (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {a : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}}

example (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (he : c 0 = horizontalRow k 0 t) (hb : horizontalRow k 0 t < μ)
    (ht : k t ≤ omegaSquareStep (k i)) :
    SeparatedSlopes k e a (c 0) (c 0) :=
  p.endpoint_slopes h he hb ht

example (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (z : SeparatedSlopes k e a τ χ)
    (hu : U.IsUltrafilterDual) (hl : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le U) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ ∀ g : Point δ → ℕ, HeightDiverges U g →
      (U.Eventually fun j => D (g j) ≤ Function.invFun e j) →
      HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length χ) := by
  obtain ⟨D,hD,_,hf⟩ := z.graphs h p.increasing.injective
  exact ⟨D,hD,fun g => (hf U hu hl g).2⟩
end SlopeTransferExamples

section WallTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K U : PcfProject.Ideal (Point δ)}

example (z : WallAlternative k i t U τ) (hu : U.IsUltrafilterDual) :
    AdjacentWalls k i t U τ := z.adjacent hu

example (z : WallAlternative k i t K (horizontalRow k 0 t))
    (hne : ∀ ρ, k i < ρ → ρ < horizontalRow k 0 t →
      ¬ FloorDip k K ρ (horizontalRow k 0 t)) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length (horizontalRow k 0 t)) := by
  rcases z.endpoint with h|⟨ρ,hρ,hρ',hh⟩
  · exact h
  exact (hne ρ hρ hρ' hh).elim
end WallTransferExamples

section ThresholdTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ σ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}} {C S : Set (Point δ)}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {a d : ℕ}

example (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d)
    (hj : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    ThresholdStage k i K σ (c 0) := z.stage p h hs hj he

example (z : ThresholdStage k i U σ τ) (hu : U.IsUltrafilterDual) (hi : k i < σ) :
    ThresholdResponse k i U σ τ := z.response hu hi
end ThresholdTransferExamples

section ThresholdArrivalExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ σ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}} {C S : Set (Point δ)}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {a d : ℕ}

example {Z : Set ℕ} (r : ReachableHeights c σ Z) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hσ : σ ≤ omegaSquareStep (k t)) : ∃ s ≥ t, σ = horizontalRow k 0 s :=
  (r.square p h hd he hσ).receiver r.cofinal

example {Z : Set ℕ} (r : ReachableHeights c σ Z) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hσ : σ ≤ μ) (hn : ¬ PersistentLanding k t a c σ Z) :
    ∃ q > t, Order.cof (Iio q) = ℵ₀ ∧ omegaSquareStep (k t) ≤ k q ∧
      k q < σ ∧ σ ≤ pseudopower (k q) := by
  obtain ⟨q,hq⟩ := (r.rigidity p h hd he hσ).resolve_left hn
  exact ⟨q,hq.later,hq.countable,hq.jump,hq.accumulation.smaller,hq.accumulation.bound⟩
end ThresholdArrivalExamples

section HeightPaletteTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ σ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}} {C S : Set (Point δ)}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {a d : ℕ}

example (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hTop : c 0 ≤ omegaSquareStep (k t)) : (lateValues c).Finite :=
  (z.decode_square p h hd he hTop).finite p h

example (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hTop : c 0 ≤ omegaSquareStep (k t)) (hn : ¬ PersistentLanding k t a c σ univ) :
    IsCofinal {n | σ < c (n+1) ∧ c (n+2) < σ} :=
  (((z.decode_square p h hd he hTop).palette p h).least_or_cross p h z |>.resolve_left hn).2
end HeightPaletteTransferExamples

section FirstBlockTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {b c : ℕ → Cardinal.{w}} {S : Set (Point δ)}
  {a R : ℕ}

example (w : SimultaneousFirstBlock k μ S i t a R e c b) (n : ℕ) :
    FirstBlockCuts k i ((PcfProject.Ideal.finiteSet ℕ).pushforward e)
      (a+n) (c (n+1)) (finStep (k i) (R+1)) :=
  w.cuts _ (PcfProject.Ideal.finiteSet_isProper.pushforward e) (fun _ h => h) n R le_rfl

example (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (hj : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (n r : ℕ) (hr : R ≤ r)
    (s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1)))
    (p : RowScale K s) (z : Point (c (n+1))) (hz : Order.cof (Iio z) = finStep (k i) (r+1))
    g (hg : ScaleCut K s z g) : K.Eventually fun j => (g j).cof < k j :=
  (w.cuts K hj he n r hr).all_low s p z hz g hg

end FirstBlockTransferExamples

section LowCutTransferExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {K : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {v : ℕ → Point δ → Cardinal.{w}} {H : Point δ → ℕ}

example (p : LowCutSweep k i e v H) :
    HasTrueCofinality (frame (fun j => v (H j) j) ((PcfProject.Ideal.finiteSet ℕ).pushforward e))
      (length (horizontalRow k 0 i)) := p.on_ladder

example (p : LowCutSweep k i e v H)
    (hj : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (g : Point δ → ℕ) (hg : HeightDiverges K g) (hl : K.Eventually fun j => g j ≤ H j) :
    HasTrueCofinality (frame (fun j => v (g j) j) K) (length (horizontalRow k 0 i)) :=
  (p.2 K hj he g hg hl).2

end LowCutTransferExamples

section LowCutOuterExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {K : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{w}} {S T : Set (Point δ)} {a R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}

example (z : LowCutAssembly k S i R e x v H q)
    (hj : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).pushforward q = K := (z.split hj he).project

example (z : LowCutAssembly k S i R e x v H q) (p : FirstGapLadder k μ T i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    HasTrueCofinality (frame (cutSubstitute v H q (fun _ => 0)) (K.fubini (innerCutLaw x)))
      (length (c 0)) := (z.actual p hk hj he).1

example (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) (h : Point δ → ℕ) :
    HasTrueCofinality (frame (fun j => horizontalRow k (aboveSlot R (h j) j) j) K) (length τ) ↔
    HasTrueCofinality (frame (cutSubstitute v H q h) (K.fubini (innerCutLaw x))) (length τ) :=
  z.transport hk hj he h τ

end LowCutOuterExamples

section WidthReadoutExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {M h : Point δ → ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hm : U.Eventually fun l => h l ≤ M (q l)) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) :=
  z.same_law_iff hr hj he hu hle hm

example (z : LowCutAssembly k S i R e x v H q)
    (hg : StrictMono k) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hle : (K.fubini (innerCutLaw x)).Le U) :
    U.Eventually fun l => widthProfile v H q h l < k l ∧ k l < k (q l) ∧
      k (q l) < widthAssigned k R (q l,h l) := z.separated hg he hle h

end WidthReadoutExamples

section EscapingOwnersExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {M h : Point δ → ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsUltrafilterDual) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) :=
  z.capped_iff hr hj he hu hle hz

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l)
    (hg : ∀ B : Point δ → ℕ, U.Eventually fun l => B (q l) < h l) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length τ) ↔
      HasTrueCofinality (frame (fun l => v (q l) (h l) l) U) (length τ) :=
  z.escape_low hr.aleph hj he hu hle hz hg

end EscapingOwnersExamples

section UniversalReadersExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {M h : Point δ → ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    (∃ P : PcfProject.Ideal (Point δ × ℕ), P.IsProper ∧ K.Le (P.pushforward Prod.fst) ∧
      HasTrueCofinality (frame (widthAssigned k R) P) (length τ)) ↔
    (∃ U : PcfProject.Ideal (Point δ), U.IsProper ∧ (K.fubini (innerCutLaw x)).Le U ∧
      HasTrueCofinality (frame (widthProfile v H q (ownerColour x H q)) U)
        (length τ)) :=
  z.reader_spectrum hr hj he

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) :=
  z.proper_capped_iff hr hj he hu hle hz

end UniversalReadersExamples

section AllSlotReadersExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {K U : PcfProject.Ideal (Point δ)}
  {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {M h : Point δ → ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}

example (z : LowCutAssembly k S i R e x v H q) :
    LowCutAssembly k S i R e x (fun j => clipCut (v j) (H j)) H q :=
  z.normalized

example (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality
        (frame (widthProfile (fun j => clipCut (v j) (H j)) H q h) U) (length τ) := by
  rw [widthProfile_clip]
  exact (z.clip_iff hr he hu hle h).trans
    (z.proper_capped_iff hr hj he hu hle (U.eventually_of_forall fun _ => min_le_right _ _))

end AllSlotReadersExamples

section MixedLowCutsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{w}} {A : Point δ → ℕ}

example (s : LowCutLayer k S i R e y A)
    (hr : CutRowData k μ G C) {P : PcfProject.Ideal (Point δ × ℕ)} (hp : P.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst))
    (hw : HeightDiverges P Prod.snd) :
    HasTrueCofinality (frame (fun z => clipCut y A z.2 z.1) P)
      (length (horizontalRow k 0 i)) := by
  refine s.mixed_read hr ?_ hp he hw
  have hδ : #(Point δ) = δ := mk_ord_toType _
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hδ]
  exact (mul_le_mul' le_rfl hr.uncountable.le).trans_eq (mul_eq_self hr.uncountable.le)

end MixedLowCutsExamples

section JointCutReadersExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}
  {K : PcfProject.Ideal (Point δ)} {P : PcfProject.Ideal (Point δ × ℕ)}

example (z : LowCutAssembly k S i R e x v H q) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (stationCylinder (K.fubini (innerCutLaw x))).Le P) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (q p.1,p.2)) P) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  z.joint_iff hr hk he hp (stationCylinder_le.mp hl)

example (z : LowCutAssembly k S i R e x v H q) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (jointLow v H q) P) (length τ) :=
  z.joint_projected hr hk he hp hl

end JointCutReadersExamples

section RelativeCutGeneratorsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{w}} {H : Point δ → Point δ → ℕ}
  {K : PcfProject.Ideal (Point δ)} {P : PcfProject.Ideal (Point δ × ℕ)}

example (z : LowCutAssembly k S i R e x v H q) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (fun p => widthAssigned k R (pairOwner q p)) τ) =
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) τ) :=
  z.joint_thresholds hr hk he τ

example {X : Type w} {J : PcfProject.Ideal X} {a : X × ℕ → Cardinal.{w}}
    {Y : Set (X × ℕ)} (h : (guardedIdeal (stationCylinder J) (belowIdeal a τ)).Small Y) :
    ∃ E : Set X, J.Small E ∧ (belowIdeal a τ).Small fun p => p ∈ Y ∧ p.1 ∉ E :=
  cylinder_guard_small.mp h

end RelativeCutGeneratorsExamples

section OrderedLowCutsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R n : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {Z : Point δ → ℕ → Point δ → Ordinal.{w}} {H : Point δ → Point δ → ℕ}
  {K : PcfProject.Ideal (Point δ)} {P : PcfProject.Ideal (Point δ × ℕ)}
  {D : Point δ → Cardinal.{w}}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

example (z : OrderedCutAssembly k S i R e x Z H q s F)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually fun l => ∀ r : ℕ,
      sectionOrd F l < jointCutOrdinal Z H q (l,r) ∧
      jointCutOrdinal Z H q (l,r) < (finStep (k l) (n+1)).ord :=
  z.band he

example (z : OrderedCutAssembly k S i R e x Z H q s F) (h : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
    HasTrueCofinality (frame (fun p => (jointCutOrdinal Z H q p).cof) P) (length τ) :=
  z.read h hk he hp hl

end OrderedLowCutsExamples

section OrderedIntervalScaleExamples
open PCF PcfProject Set Cardinal
universe w

example {I : Type w} {J : PcfProject.Ideal I} {A : I → Cardinal.{w}} {τ : Cardinal.{w}}
    {F : Section A} {g : I → Ordinal.{w}} (hj : J.IsProper)
    (hr : ∀ i, (g i).cof.IsRegular)
    (hw : J.Eventually fun i => sectionOrd F i < g i ∧ g i < (A i).ord) :
    IntervalScale J F g τ ↔
      HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ) :=
  intervalScale_iff hj hr hw

example {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
    {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {R n : ℕ}
    {G : Cardinal.{w} → Set (Point δ × ℕ)}
    {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
    {Z : Point δ → ℕ → Point δ → Ordinal.{w}} {H : Point δ → Point δ → ℕ}
    {K : PcfProject.Ideal (Point δ)} {P : PcfProject.Ideal (Point δ × ℕ)}
    {D : Point δ → Cardinal.{w}}
    {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
    {F : Section (fun l => finStep (k l) (n+1))}
    (z : OrderedCutAssembly k S i R e x Z H q s F) (h : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
      IntervalScale (A := fun p : Point δ × ℕ => finStep (k p.1) (n+1)) P
        (fun p => F p.1) (jointCutOrdinal Z H q) τ :=
  z.interval_iff h hk he hp hl

end OrderedIntervalScaleExamples

section SplitExactLandingExamples
open PCF PcfProject Set Cardinal
universe w
variable {I X : Type w} {J : PcfProject.Ideal I} {D : I → PcfProject.Ideal X}
  {E : Set I} {π : X → I} {a : I → Cardinal.{w}} {b : X → Cardinal.{w}}
  {s : ∀ i, Point (a i) → Section b} {τ : Cardinal.{w}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{w}}

example [Nonempty (Iio α)] (w : SplitScales J D E π s) (p : RowScale J f) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
    ∃ z : Section a, ScaleCut J f α (sectionOrd z) ∧
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g :=
  w.cut_iff p

example [Nonempty (Iio α)] (w : SplitScales J D E π s) (p : RowScale J f)
    (ho : ScaleCut J f α (sectionOrd z)) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g ↔
      J.Eventually fun i => ScaleCut (D i) (s i) (z i) g :=
  w.prescribed p ho

end SplitExactLandingExamples

section ThreeScaleCutsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {e : ℕ → Point δ} {S C : Set (Point δ)} {a n R : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {K : PcfProject.Ideal (Point δ)} {D : Point δ → Cardinal.{w}}
  {B : Point δ → ℕ → Cardinal.{w}}

example (w : OrderedCutSpine k μ (S ∩ C) i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ) (hk : K.IsUltrafilterDual)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ D τ, SplitRowLength k i a n e x q B K D τ :=
  w.lengths h inter_subset_right n hk he

example (p : SplitRowLength k i a n e x q B K D τ)
    (m : ℕ) (hm : m < a+n) : finStep (k i) (m+1) < τ :=
  p.nu_lt m hm

end ThreeScaleCutsExamples

section SplitTrueProfilesExamples
open PCF PcfProject Set Cardinal
universe w
variable {I X : Type w} {J : PcfProject.Ideal I} {D : I → PcfProject.Ideal X}
  {a : I → Cardinal.{w}} {b : X → Cardinal.{w}} {τ ν χ : Cardinal.{w}}
  {s : ∀ i, Point (a i) → Section b} {f : Point τ → Section a}
  {p : Point τ → Section b} {α : Point τ} {z : Section a} {g : X → Ordinal.{w}}

example (h : SplitCutReadings J D s f p α z g χ ν)
    (hj : J.IsProper) : HasTrueCofinality (frame (endpointCofs (sectionOrd z)) J) (length ν) :=
  (h.outer J hj (fun _ ht => ht)).2

example (h : SplitCutReadings J D s f p α z g χ ν)
    {V : PcfProject.Ideal X} (hv : V.IsProper) (he : (J.fubini D).Le V) :
    ScaleCut V p α g ∧ HasTrueCofinality (frame (endpointCofs g) V) (length ν) :=
  h.ambient V hv he

end SplitTrueProfilesExamples

section SplitLowOrShiftExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i : Point δ} {a n r d : ℕ} {c : ℕ → Cardinal.{w}}
  {x : Point δ → ℕ → Point δ} {K : PcfProject.Ideal (Point δ)}
  {B : Point δ → ℕ → Cardinal.{w}} {A : Point δ → Cardinal.{w}}

example (p : EarlierRowAlias k K x B a n r d c i A) :
    (K.Eventually fun j => horizontalRow k 0 j < A j) ∧
    finStep (k i) (r+1) < c 0 :=
  ⟨p.reversal.large,(p.reversal.reverse 0).2.2⟩

example (p : EarlierRowAlias k K x B a n r d c i A) :
    ∃ m < n, a+m ≤ r ∧ HasTrueCofinality
      (frame (fun l => finStep (k l) (a+m+1)) (K.fubini (innerCutLaw x)))
      (length (finStep (k i) (r+1))) := by
  obtain ⟨m,_,hm,hb,_,ht⟩ := p.shift
  exact ⟨m,hm,hb,ht⟩

end SplitLowOrShiftExamples

section RecurrentMarginsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ τ : Cardinal.{w}} {i : Point δ} {T : Set (Point δ)}
  {e : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{w}} {K : PcfProject.Ideal (Point δ)}

example (h : MarginInput T A B x) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ht : PcfProject.Stationary T) :
    PcfProject.Stationary {i ∈ T | ∃ e, ReturnedMargins T B i e} :=
  h.stationary hd hu ht

example (h : ReturnedMargins T B i e) (hk : K.IsUltrafilterDual)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)
    (ht : HasTrueCofinality (frame (fun j => B j 0) K) (length τ)) : B i 0 ≤ τ :=
  h.lower K hk he 0 τ ht

end RecurrentMarginsExamples

section AllHighReturnExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {e : ℕ → Point δ} {S T : Set (Point δ)} {a n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {K : PcfProject.Ideal (Point δ)} {D : Point δ → Cardinal.{w}}
  {B : Point δ → ℕ → Cardinal.{w}} {b : ℕ → Cardinal.{w}}
  (p : ReturnedCutSpine k μ S T i t a R e x q B b)
  (hk : K.IsUltrafilterDual)
  (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le K)

include p hk he in
example (h : SplitRowLength k i a n e x q B K D τ) : omegaStep (k i) < τ :=
  (p.floor hk he h).2

include p hk he in
example : ∃ ξ, omegaStep (omegaStep (k i)) < ξ ∧
    HasTrueCofinality (frame (horizontalRow k 0) (K.fubini (innerCutLaw x))) (length ξ) := by
  obtain ⟨ξ,hξ,_,_,ht⟩ := p.terminal hk he
  exact ⟨ξ,hξ,ht⟩

end AllHighReturnExamples

section CommonFrechetReturnExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {i t : Point δ} {e f : ℕ → Point δ} {S T : Set (Point δ)} {a n R r R' : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {U : PcfProject.Ideal (Point δ)}
  {B : Point δ → ℕ → Cardinal.{w}} {b c d : ℕ → Cardinal.{w}}
  (p : ReturnedCutSpine k μ S T i t a R e x q B b)
  (z : LockedReadings k i t a R' e f x c d)
  (ha : ∀ j, ℵ₀ ≤ k j)
  (hu : U.IsProper)
  (he : (((PcfProject.Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U)

include p z ha hu he in
example : HasTrueCofinality (frame (horizontalRow k 0) U) (length (c 0)) ∧
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length (d 0)) :=
  z.extension ha (p.split (PcfProject.Ideal.finiteSet_isProper.pushforward f) z.refinement)
    hu he 0

include z ha hu he in
example (hr : R' ≤ r) :
    ¬HasTrueCofinality (frame (horizontalRow k (n+1)) U)
      (length (finStep (k i) (r+1))) :=
  z.forbid ha hr hu he n

end CommonFrechetReturnExamples

section OrderedAnchorExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ ν τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {C E : Set (Point δ)} {d n : ℕ}
  {G : Cardinal.{w} → Set (Point δ × ℕ)}
  {J U : PcfProject.Ideal (Point δ)} {q y : Point δ → Point δ}
  {V : Point δ → PcfProject.Ideal (Point δ)}
  (p : OrderedGap k μ G C E d y q V) (hj : J.IsProper) (he : J.Eventually E)
  (hu : U.IsProper) (hl : (J.fubini V).Le U)
  (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
  (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
  (hG : JechSystem (rowArray k) G)

include p hj he hl in
example : U = (U.pushforward q).fubini V :=
  (p.refine hj he hl).2

include p hj he hu hl ha hp hw hG in
example (hn : HasTrueCofinality (frame (horizontalRow k n) J) (length ν))
    (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length τ)) :
    min ν μ ≤ τ :=
  (p.ordered (r := fun _ => n) ha hp hw hG hj he hu hl hn).2.1 τ ht

end OrderedAnchorExamples

section StationaryRelayExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {T : Set (Point δ)}
  {i t : Point δ} {a R : ℕ} {V : Point δ → PcfProject.Ideal (Point δ)}
  {L : ℕ → Point δ → Cardinal.{w}} {y : Point δ → Point δ}
  {g : ℕ → Point δ → Point δ} {e f : ℕ → Point δ}
  {c b z : ℕ → Cardinal.{w}}
  (p : InterleavedReturn k μ G T i t a R V L y g e f c b z)

include p in
example (n : ℕ) : finStep (k t) (a+n+1) ≤ z (a+n+1) :=
  p.late n

include p in
example (n : ℕ) (hz : z (n+1) < μ) :
    StrictMono (g n ∘ f) ∧ HasTrueCofinality (frame (horizontalRow k (n+1))
      ((PcfProject.Ideal.finiteSet ℕ).pushforward (g n ∘ f))) (length (z (n+1))) :=
  ⟨(p.shifted_cut n).1,(p.displaced n hz).1⟩

end StationaryRelayExamples

section SharedCutFlatteningExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E H T : Set (Point δ)}
  {i : Point δ} {m n a : ℕ}

example (h : CutRowData k μ G C) (hm : m < n+1) :
    i ∉ StrictLimitPoints {j ∈ C | (j,n+1) ∈ G (finStep (k i) m)} :=
  h.no_cofinal_earlier_row hm

example (z : SharedCutFamily k E H a) (ht : T ⊆ H) (hn : T.Nonempty)
    (hs : T.Countable) :
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ i ∈ T, ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ :=
  z T ht hn hs

example {X Y : Set (Point δ)} {R : ℕ} {e : ℕ → Point δ}
    {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
    {L : ℕ → Point δ → Cardinal.{w}} {b c : ℕ → Cardinal.{w}} {z : ℕ × ℕ → Prop}
    (p : SharedCutWitness k G E T X Y i a R e x q L b c z)
    {U : PcfProject.Ideal (Point δ)} (h : CutLaw Y i U) {r : ℕ} (hr : R ≤ r) :
    ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1))) :=
  p.omitted U h m r hr

example {X Y : Set (Point δ)} {R : ℕ} {e : ℕ → Point δ}
    {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
    {L : ℕ → Point δ → Cardinal.{w}} {b c : ℕ → Cardinal.{w}} {z : ℕ × ℕ → Prop}
    (p : SharedCutWitness k G E T X Y i a R e x q L b c z)
    {J : PcfProject.Ideal (Point δ)}
    (hl : (((PcfProject.Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    J.Eventually Y :=
  (p.retained hl).1

end SharedCutFlatteningExamples

section ProfileAllLandingExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T X Y Z : Set (Point δ)}
  {i : Point δ} {a R : ℕ} {e : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {L : ℕ → Point δ → Cardinal.{w}} {b c : ℕ → Cardinal.{w}}
  {z : ℕ × ℕ → Prop}

example (w₀ : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g, (∀ m, (d m).Hit i q (g m)) ∧
      ∃ Z u, ProfileRectangle k i Y Z e x q u (fun m => (d m).rank) g := by
  obtain ⟨g,hg,_,hz⟩ := w₀.profile_rectangle h hi d
  exact ⟨g,hg,hz⟩

example {u : Point δ → ℕ} {r : ℕ → ℕ} {g : ℕ → Point δ → Ordinal.{w}}
    (v : ProfileRectangle k i Y Z e x q u r g)
    {I : Type w} (hI : #I ≤ δ) (K : PcfProject.Ideal I) (hp : K.IsProper)
    (l : I → Point δ) (t : I → ℕ) (hz : K.Eventually fun y => l y ∈ Z)
    (hf : ∀ j < i, K.Eventually fun y => j < l y)
    (ht : K.Eventually fun y => t y ≤ u (q (l y))) (hr : HeightDiverges K (r ∘ t)) :
    HasTrueCofinality (frame (fun y => endpointCofs (g (t y)) (l y)) K)
      (length (Order.succ (omegaStep (k i)))) :=
  ((v.read hI K hp l t hz hf ht).classify _).mpr (.inr ⟨hr,rfl⟩)

end ProfileAllLandingExamples

section OwnerAllSpectraExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T X Y Z : Set (Point δ)}
  {i j : Point δ} {m n a R : ℕ} {e : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {L : ℕ → Point δ → Cardinal.{w}} {b c : ℕ → Cardinal.{w}}
  {z : ℕ × ℕ → Prop} {d : ℕ → ProfileRequest k e x L c a R}
  {g : ℕ → Point δ → Ordinal.{w}} {η : ℕ → Point δ → Cardinal.{w}} {h u t : Point δ → ℕ}

example (w₀ : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hc : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g Z h η u, ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g ∧
      OwnerBands i d g η Z q h u := by
  obtain ⟨g,Z,h,η,u,_,hv,hw⟩ := w₀.owner_spectra hc hi d
  exact ⟨g,Z,h,η,u,hv,hw⟩

example (ht : OwnerTest d g η Z q m n j) :
    η m j ≠ L n j ∧ ∀ l ∈ ownerPacket Z q j, η m j ≠ horizontalRow k n l :=
  ht.not_original

example (w₀ : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (ha : OwnerBands i d g η Z q h u)
    (J : PcfProject.Ideal (Point δ)) (hj : J.IsProper)
    (he : ((PcfProject.Ideal.finiteSet ℕ).pushforward e).Le J)
    (ht : J.Eventually fun j => t j ≤ u j) (hs : HeightDiverges J (fun j => (d (t j)).rank)) :
    HasTrueCofinality (frame (fun j => η (t j) j) J) (length (Order.succ (omegaStep (k i)))) :=
  (ha.read w₀ v hj he ht).mpr (.inr ⟨hs,rfl⟩)

end OwnerAllSpectraExamples

section MenuGlobalExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T X Y Z : Set (Point δ)}
  {i j : Point δ} {m n a R : ℕ} {e : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {L : ℕ → Point δ → Cardinal.{w}} {b c : ℕ → Cardinal.{w}}
  {z : ℕ × ℕ → Prop} {d : ℕ → ProfileRequest k e x L c a R}
  {g : ℕ → Point δ → Ordinal.{w}} {η : ℕ → Point δ → Cardinal.{w}} {h u t : Point δ → ℕ}

variable {r : ℕ → ℕ} {V : Set (Point δ)} {τ : Cardinal.{w}} {M : Set ℕ}
  {F : Cardinal.{w} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))} {N : ℕ}

example (w₀ : WholeMenu k i a g r e x q Y Z u V t F N)
    (hm : ∀ n, ∃ m ∈ M, n < r m) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M)
      (Order.succ (omegaStep (k i))) :=
  w₀.unbounded hm

example (w₀ : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ)
    (hp : OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ :=
  w₀.global_disjoint hχ hp

end MenuGlobalExamples

section ClubScoreLawExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E : Set (Point δ)}
  {s : ℕ → Point δ → Cardinal.{w}} {P : Point δ → Set (PcfProject.Ideal (Point δ))}
  {W : ℕ → Point δ → Set (PcfProject.Ideal (Point δ))}

example (w₀ : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (n : ℕ) :
    IsNormalIdeal (pressureIdeal (W n) hd h.uncountable) :=
  (w₀.pressure n).normal hd h.uncountable

example (w₀ : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    HasTrueCofinality (frame (s 1) (pressureIdeal (W 2) hd h.uncountable))
      (length (Order.succ μ)) :=
  w₀.first_true h hd hm he

example (w₀ : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (U : PcfProject.Ideal (Point δ)) (hU : U.IsUltrafilterDual)
    (he : (w₀.join hd h.uncountable).Le U) :
    ∃ V : PcfProject.Ideal (Point δ), V.IsUltrafilterDual ∧ V.Eventually E ∧
      (∀ D : Set (Point δ), IsClub D → V.Eventually D) ∧
      ∀ n (τ : Cardinal.{w}), HasTrueCofinality (frame (s n) U) (length τ) ↔
        HasTrueCofinality (frame (horizontalRow k n) V) (length τ) :=
  w₀.same h hd hU he

end ClubScoreLawExamples

section MovingTriangleSupplyExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k b : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E : Set (Point δ)}
  {V : PcfProject.Ideal (Point δ)} {a : ℕ}
  {L : PcfProject.Ideal (Point δ × Point δ)}

example (w₀ : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    (clubTriangle (HighContact k E a) hd h.uncountable).pushforward Prod.snd =
      (pointNS hd h.uncountable).localize E :=
  (w₀.projections hd h.uncountable).2

example (w₀ : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hv : V.IsUltrafilterDual) (he : ((pointNS hd h.uncountable).localize E).Le V) :
    ∃ K : PcfProject.Ideal (Point δ × Point δ), K.IsUltrafilterDual ∧
      MovingTriangle k G E a V K ∧
        (pressureIdeal (HighContact k E a) hd h.uncountable).Le (K.pushforward Prod.fst) :=
  w₀.moving_ultra h hd hv he

example (w₀ : MovingTriangle k G E a V L)
    (hu : ℵ₀ < δ) (hb : ClubReading b) :
    HasTrueCofinality (frame (b ∘ Prod.snd) L) (length τ) ↔
      HasTrueCofinality (frame b V) (length τ) :=
  w₀.preserves hu hb

end MovingTriangleSupplyExamples

section SmallCoupledCutsExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E : Set (Point δ)}
  {V : PcfProject.Ideal (Point δ)} {a d : ℕ} {J Y : Type w} {D : PcfProject.Ideal Y}
  {H : J → Point δ → ℕ} {F B : J → Set (Point δ)}
  {z : J → Y → Cardinal.{w}} {s : ℕ → Y → Cardinal.{w}}
  {e : Y → CutFiber (HighContact k E a)}

example (t : ScheduledLift k V H F B e D z s) (m : ℕ) :
    HasTrueCofinality (frame (s m) D) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k m) V) (length τ) :=
  (t.fixed m).score τ

example (t : ScheduledLift k V H F B e D z s) (y : Y) (m : ℕ) (hm : a ≤ m) :
    finStep (omegaStep (k (e y).site)) (m+1) ≤ s (m+1) y ∧ s (m+1) y ≤ s 0 y :=
  (t.high y).2.2.2 m hm

example (t : ScheduledLift k V H F B e D z s)
    (h : CutRowData k μ G C) (m : Y → ℕ)
    (ht : HasTrueCofinality (frame (fun y => s (m y) y) D) (length τ)) :
    HasTrueCofinality (frame (rowArray k)
      (D.fubini fun y => (e y).law.pushforward (fun j => (j,m y)))) (length τ) :=
  (t.reselect h m).mp ht

end SmallCoupledCutsExamples

section AddressLawSpectrumExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E D : Set (Point δ)}
  {P : Point δ → Set (PcfProject.Ideal (Point δ))}
  {p : CutFiber P → ℕ → AddressBook δ}

example (q : AddressTable k μ D p) (hD : IsClub D) (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (m : ℕ) :
    ReadingSet (addressValue k μ)
      ((cutFiberIdeal P hd h.uncountable).pushforward fun x => p x m) =
      ReadingSet (horizontalRow k (m+1)) ((pointNS hd h.uncountable).localize E) :=
  q.source hD w h hd m

example (q : AddressTable k μ D p) (hD : IsClub D) (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let L := K₀.pushforward fun x => p x (m x)
    HasTrueCofinality (frame (addressValue k μ) L) (length τ) ↔
      ∀ r ∈ hitHeights k μ K₀ m, topHeight μ r = τ :=
  (q.mixed hD w h hd hc m τ).2

end AddressLawSpectrumExamples

section TopReturnAlternativesExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E D : Set (Point δ)}
  {P : Point δ → Set (PcfProject.Ideal (Point δ))}
  {p : CutFiber P → ℕ → AddressBook δ} {d : ℕ}

example (h : CutRowData k μ G C) (V : PcfProject.Ideal (Point δ))
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j) (r : ℕ) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) ↔
      ∀ b : Point δ → ℕ, ∃ g : Point δ → ℕ, (V.Eventually fun j => b j ≤ g j) ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1))) :=
  h.cofinal_graph_test hv hc r

example (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd h.uncountable) :
    HasTrueCofinality (frame (horizontalRow k 0) ((pointNS hd h.uncountable).localize E))
      (length (Order.succ (omegaStep μ))) :=
  p₀.total h hc q (global_trace_proper hd h.uncountable q.stationary) (fun _ hx => hx)

example (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd h.uncountable) (w : ClubReservoir E P)
    (t : AddressTable k μ D p) (hD : IsClub D) (m : CutFiber P → ℕ) :
    let K₀ := cutFiberIdeal P hd h.uncountable
    let A := hitHeights k μ K₀ m
    τ ∈ ReadingSet (addressValue k μ) (K₀.pushforward fun x => p x (m x)) ↔
      (∃ r ∈ A, topHeight μ r = τ) ∨
      (τ = Order.succ (omegaStep μ) ∧ ∀ n : ℕ, ∃ r ∈ A, n ≤ r.down) :=
  p₀.exact_spectrum h hc w q t hD m τ

end TopReturnAlternativesExamples

section CutColorReturnExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E : Set (Point δ)}
  {P : Point δ → Set (PcfProject.Ideal (Point δ))}
  {J V : PcfProject.Ideal (Point δ)} {d a : ℕ}

example (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a) (T : Set (Point δ)) :
    clubSites (HighContact k E a) T = panelGap k E a T :=
  h.contact_gap q hd ha hp T

example (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubPressure E (HighContact k E a))
    (hj : J.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (∃ K : PcfProject.Ideal (CutFiber (HighContact k E a)), K.IsUltrafilterDual ∧
      K.pushforward CutFiber.site = J ∧ K.fubini CutFiber.law = V) ↔
      ∀ T : Set (Point δ), V.Eventually T → J.Eventually (panelGap k E a T) :=
  h.joint_gap_ultra_iff q hd ha hp w hj hv

example (h : ∀ x : CutFiber P, x.law.IsUltrafilterDual)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    CutSelfReturn P hd hu ↔ CutColorEdge P := cutSelfReturn_iff h hd hu

end CutColorReturnExamples

section ReversalForkAlternativesExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T D S : Set (Point δ)}
  {W : Point δ → PcfProject.Ideal (Point δ)} {U : PcfProject.Ideal (Point δ)}
  {s : ℕ → Point δ → Point δ} {a : ℕ} {i : Point δ}
  {m r : ℕ → ℕ} {f : ℕ → Cardinal.{w}} {B : Point δ → ℕ} {z : Point δ → Point δ}

example (h : CutRowData k μ G C) (v : ReversalSystem k μ E T D a W s)
    (hS : S ⊆ T) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary (ForkSites k E S) := v.forks h hS hs

example (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) {A : Type w} {J : PcfProject.Ideal A} (hA : #A ≤ δ)
    (hp : J.IsProper) {o : A → Point δ} {y : A → ℕ}
    (hs : U.Le (J.pushforward o)) (hb : J.Eventually fun x => y x < B (o x)) :
    ReverseReadings k i J (z ∘ o) o (fun x => s (m (y x)) (o x)) (m ∘ y) (r ∘ y) :=
  v.mixed h hA hp hs hb

example (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) : ∃ t g τ, OriginalFork k E T i U z t g τ :=
  v.fork h

end ReversalForkAlternativesExamples

section TerminalColumnStrongExamples
open PCF PcfProject Set Cardinal
universe w
variable {δ μ τ : Cardinal.{w}} {k p q : Point δ → Cardinal.{w}}
  {G : Cardinal.{w} → Set (Point δ × ℕ)} {C E T D S H : Set (Point δ)}
  {U : PcfProject.Ideal (Point δ)} {a d b : ℕ} {i j : Point δ}

example (h : CutRowData k μ G C) (w : NestedTrace k μ G E d)
    (u : CutLaw E i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k E i τ := w.maximum h u ht

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ) (ht : OnSupport p D τ) :
    ¬ OnSupport q D τ := z.disjoint h he hl ht

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (hi : i ∈ T ∩ D) (hj : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ pseudopower (k i) :=
  ((z.exact h hi).2.2.2 j hj).trans (z.exact h hi).2.2.1.2.2.1

example (h : CutRowData k μ G C) (z : TerminalColumnPair k μ G E T D d b p q)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) :
    ∃ A ⊆ S, ∃ B ⊆ H, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ n ≥ a, MenuApart k A B n n μ ∧
        (∀ i ∈ T ∩ D, ∀ U, CutLaw A i U → FullRowsOn k U i n (p i)) ∧
        (∀ i ∈ E ∩ D, ∀ U, CutLaw B i U → FullRowsOn k U i n (q i)) := by
  obtain ⟨A,hA,B,hB,ha,hb,n,hn,_,_,_,v,u,_,_,hh⟩ := z.strong h hd he hs hS ht hH a
  exact ⟨A,hA.trans inter_subset_left,B,hB.trans inter_subset_left,ha,hb,
    n,hn,hh,v.full,u.full⟩

end TerminalColumnStrongExamples

section CoveringHullsExample
open PCF Cardinal Set
universe w
variable {I : Type w} [Nonempty I] {a : I → Cardinal.{w}} {δ μ : Cardinal.{w}}

example (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i)
    (ht : δ ≤ μ) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, δ ≤ ν → ν < μ → Order.succ ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ Order.cof (Section a) ∧
      ∀ S : Set (Point μ), #S ≤ δ → ∃ C ∈ P, S ⊆ C ∧ #C ≤ δ := by
  obtain ⟨P,hP,hb',h⟩ := characteristic_blocks hr hd hu hi ha ht hb hall
  refine ⟨P,hP,fun S hs => ?_⟩
  obtain ⟨C,hC,hS⟩ := h S hs
  exact ⟨C,hC,hS,hb' _ hC⟩
end CoveringHullsExample

section SmallIntervalCoverExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : κ < #X) (hi : #I ≤ κ)
    (h : ∀ ν, ν ∈ range a ↔ ν.IsRegular ∧ κ < ν ∧ ν < #X) :
    IsGreatest {τ | Possible a τ} (Order.cof (FixedSets X κ)) := by
  have he (i) := (h _).mp (mem_range_self i)
  refine small_interval_max hk hx hl (fun i => (he i).1) hi
    (fun i => (he i).2.1) (fun i => (he i).2.2) ?_
  intro ν hν hv
  have hlt := Order.succ_le_iff.mp hν
  exact (h _).mpr ⟨isRegular_succ (hk.trans hlt.le),hlt.trans (Order.lt_succ _),
    hx.isSuccLimit.succ_lt hv⟩
end SmallIntervalCoverExample

section SubsetPowersExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : (#X).IsStrongLimit)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    Cardinal.IsRegular (2 ^ #X) :=
  (small_interval_strong_limit hk hx hl ht hr hi ha hb hall).1.1
end SubsetPowersExample

section SmallIntervalPPExample
open PCF Cardinal Set
universe w
variable {I X : Type w} {a : I → Cardinal.{w}} {κ : Cardinal.{w}}

example (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (hl : (#X).IsStrongLimit)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a)
    (h : pseudopower #X = Order.succ #X) :
    2 ^ #X = Order.succ #X :=
  (small_interval_pp_strong_limit hk hx hl ht hr hi ha hb hall).2.symm.trans h
end SmallIntervalPPExample

section AlephSpectrumExample
open PCF
universe w

example (hl : (ℵ_ Ordinal.omega0.{w}).IsStrongLimit) (τ : Cardinal.{w}) (hr : τ.IsRegular)
    (h₁ : ℵ_ Ordinal.omega0 < τ) (h₂ : τ ≤ 2 ^ (ℵ_ Ordinal.omega0)) :
    Represented (ℵ_ Ordinal.omega0) ℵ₀ τ :=
  (aleph_omega_spectrum hl).mpr ⟨hr,h₁,h₂⟩

end AlephSpectrumExample

section AlephIndexExample
open PCF
universe w

example : (ℵ_ Ordinal.omega0.{w}) ^ ℵ₀ <
    ℵ_ (Order.succ ((2 : Cardinal.{w}) ^ ℵ₀)).ord :=
  aleph_omega_index.2

end AlephIndexExample

section SimultaneousReduction
open PCF PcfProject
universe w₁₅
variable {I R : Type w₁₅} {a : I → Cardinal.{w₁₅}} {δ ρ τ : Cardinal.{w₁₅}}

example (hr : ∀ i, (a i).IsRegular) (ht : CompletePossible a ρ τ)
    (hm : ∀ ν, Possible a ν → ν ≤ τ) (S : R → Set I)
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hsr : ℵ₀ ≤ #R) (hk : #R < δ) :
    ∃ (X : Type w₁₅) (b : X → Cardinal.{w₁₅}) (L : R → Set X),
      (∀ r, (L r).Finite ∧ ∀ x ∈ L r, OnSupport a (S r) (b x)) ∧
      ∀ U : Set R, (∀ i, ∃ r ∈ U, i ∈ S r) →
        CompletePossible (fun x : (⋃ r ∈ U, L r) => b x.val) ρ τ := by
  obtain ⟨X,b,L,_,hL,hsim⟩ := simultaneous_size_reduction hr isRegular_aleph0 ht hm S
    hd hu hi ha hsr hk
  exact ⟨X,b,L,fun r => ⟨finite_coe_iff.mp (mk_lt_aleph0_iff.mp (hL r).1),fun x hx =>
    (completeOn_aleph0_iff hr).mp ((hL r).2 x hx)⟩,fun U h => (hsim U h).1⟩
end SimultaneousReduction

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
    ∃ b : Set ℕ, J.Small b ∧ ∀ n, (X n ∩ b).Infinite :=
  ((h.of_kb hk).tight hj).infinite_hits hj hx

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : Raving (generatedIdeal A)) :
    Tight A ∧ MAD A := by
  have ht := tight_of_strong ha (h.strong (generated_admissible ha))
  exact ⟨ht,ht.weaklyTight.mad⟩

example {I : SetIdeal ℕ} (hi : Admissible I) (h : Raving I)
    (X : ℕ → Set (Set ℕ)) (hx : UniversalGamma I X) (hne : ∀ n, (X n).Nonempty) :
    ∃ b : Set ℕ, I.Small b ∧ ∀ n, ∃ s ∈ X n, s ⊆ b := (raving_iff hi).mp h X hx hne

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

section MillerMadConsumers
open MADTheory Invariants Forcing

example {A : Set (Set ℕ)} {p : MadMiller.Algebra} {v : ℕ → MadMiller.Algebra}
    (hp : p ≠ ⊥) (h : p ≤ infiniteValue v) (f : ∀ a ∈ A, p ≤ finiteOn v a) :
    ∃ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w ∧
      ∀ s, InIdeal A s → finiteOn w s = ⊤ := by
  obtain ⟨w,hw,hf⟩ := MadMiller.destruction_transfer hp h f
  exact ⟨w,hw,fun _ hs => top_unique (finiteOn_ideal hs (fun a ha => (hf a ha).ge))⟩

example {A : Set (Set ℕ)}
    (h : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) (v : ℕ → MadMiller.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  MadMiller.of_cohen h inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : boundingNumber = 𝔠) :
    ∃ A, Tight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ v : ℕ → MadMiller.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ht,hs,hm,hc⟩ := tight_of_b_eq_c h
  exact ⟨A,ht,hs,hm,hc,fun _ hv => MadMiller.preserves_tight ht hv⟩
end MillerMadConsumers

section MillerTraceConsumers
open Invariants Forcing SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber) :
    ¬ Katetov (generatedIdeal A) MadMiller.trace :=
  fun h => small.not_ge (MadMiller.dominating_le_of_reduction ha h)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    (v : ℕ → MadMiller.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  MadMiller.of_lt_d ha small inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : MADTheory.almostDisjointnessNumber < dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = MADTheory.almostDisjointnessNumber ∧
      ∀ v : ℕ → MadMiller.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ha,hc⟩ := MADTheory.spectrum_min.1
  exact ⟨A,ha,hc,fun _ hv => MadMiller.preserves_small ha (hc.trans_lt h) hv⟩
end MillerTraceConsumers

section MillerUnboundedConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J) :
    MadMiller.Destroys J (⊤ : MadMiller.Algebra) ↔ Katetov J MadMiller.trace :=
  (MadMiller.miller_local_iff_top hj).symm.trans (MadMiller.miller_iff_trace hj)

example {A : Set (Set ℕ)} (ha : MAD A) (h : MADTheory.Tight A) :
    ¬ Katetov (generatedIdeal A) MadMiller.trace :=
  (MadMiller.mad_iff_trace ha).mp fun _ hw => MadMiller.preserves_tight h hw

example {B : Type} [CompleteBooleanAlgebra B] {p : B} {x : ℕ → ℕ → B}
    {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hx : PartitionName x)
    (ub : ∀ g, p ≤ (leStar x (checkName B g))ᶜ)
    (red : Katetov (generatedIdeal A) MadMiller.trace) :
    ∃ w : ℕ → B, p ≤ infiniteValue w ∧ p ≤ ⨅ a : A, finiteOn w a.val := by
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  obtain ⟨w,inf,small⟩ := MadMiller.from_unbounded hj red hx ub
  exact ⟨w,inf,le_iInf fun a => small _ (inIdeal_of_mem a.property)⟩
end MillerUnboundedConsumers

section MillerDomainConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J)
    {b : MadMiller.Algebra} {v : ℕ → MadMiller.Algebra} (hb : b ≠ ⊥)
    (hi : b ≤ infiniteValue v) (hm : ∀ a : Set ℕ, J.Small a → b ≤ finiteOn v a) :
    KatetovBlass J MadMiller.trace :=
  (MadMiller.trace_iff_katetovBlass hj).mp (MadMiller.trace_reduction hb hi hm)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    {W : Set (List ℕ)} (hW : Positive MadMiller.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, (generatedIdeal A).Small a ∧
      Positive MadMiller.trace (Subtype.val '' (f ⁻¹' a : Set W)) :=
  MadMiller.no_trace_iff_positive.mp
    (fun h => small.not_ge (MadMiller.dominating_le_of_reduction ha h)) W hW f
end MillerDomainConsumers

section MadSacksConsumers
open Forcing MADTheory Invariants

example {A : Set (Set ℕ)} (h : Tight A) (v : ℕ → ℕ → Sacks.Algebra)
    {p : Sacks.Algebra} (hp : p ≠ ⊥) (hv : ∀ j, PositiveBelow A p (v j)) :
    ∃ r : Sacks.Poset, cone r ≤ p ∧ ∃ b, InIdeal A b ∧ ∀ j, cone r ≤ meetValue (v j) b :=
  Sacks.preserves_tight h v hp hv

example {A : Set (Set ℕ)} (h : Tight A) (v : ℕ → ℕ → Sacks.Algebra)
    {p : Sacks.Algebra} (hv : ∀ j, PositiveBelow A p (v j)) :
    p ≤ ⨆ b, ⨆ _ : InIdeal A b, ⨅ j, meetValue (v j) b :=
  Sacks.hits_value (I := generatedIdeal A) h.2 v hv

example {A : Set (Set ℕ)} (h : Tight A) {v : ℕ → Sacks.Algebra}
    {p : Sacks.Algebra} (hv : p ≤ infiniteValue v)
    (ho : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ :=
  Sacks.mad_below h hv ho

example (h : boundingNumber = 𝔠) :
    ∃ A : Set (Set ℕ), CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ht,hc,hm,he⟩ := tight_of_b_eq_c h
  exact ⟨A,hc,hm,he,fun _ hv => Sacks.preserves_mad ht hv⟩

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : MADValue Sacks.Algebra ℵ₁ :=
  Sacks.mad ch

end MadSacksConsumers

section SacksTraceConsumers
open Invariants Forcing SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠) :
    ¬ Katetov (generatedIdeal A) Sacks.trace :=
  fun h => small.not_ge (Sacks.continuum_le_of_reduction ha h)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    (v : ℕ → Sacks.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Sacks.of_lt_continuum ha small inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : MADTheory.almostDisjointnessNumber < 𝔠) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = MADTheory.almostDisjointnessNumber ∧
      ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ha,hc⟩ := MADTheory.spectrum_min.1
  exact ⟨A,ha,hc,fun _ hv => Sacks.preserves_small ha (hc.trans_lt h) hv⟩
end SacksTraceConsumers

section SacksNewRealConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J) :
    Sacks.Destroys J (⊤ : Sacks.Algebra) ↔ Katetov J Sacks.trace :=
  (Sacks.sacks_local_iff_top hj).symm.trans (Sacks.sacks_iff_trace hj)

example {A : Set (Set ℕ)} (ha : MAD A) (h : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) :
    ¬ Katetov (generatedIdeal A) Sacks.trace :=
  (Sacks.mad_iff_trace ha).mp fun _ hw =>
    Sacks.of_cohen ha h (le_top.trans (infiniteValue_iff.mpr hw).ge)
      (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

example {B : Type} [CompleteBooleanAlgebra B] {p : B} {x : ℕ → Bool → B}
    {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hx : PartitionName x)
    (ub : Sacks.Fresh x p)
    (red : Katetov (generatedIdeal A) Sacks.trace) :
    ∃ w : ℕ → B, p ≤ infiniteValue w ∧ p ≤ ⨅ a : A, finiteOn w a.val := by
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  obtain ⟨w,inf,small⟩ := Sacks.from_new_real hj red hx ub
  exact ⟨w,inf,le_iInf fun a => small _ (inIdeal_of_mem a.property)⟩
end SacksNewRealConsumers

section SacksDomainConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J)
    {b : Sacks.Algebra} {v : ℕ → Sacks.Algebra} (hb : b ≠ ⊥)
    (hi : b ≤ infiniteValue v) (hm : ∀ a : Set ℕ, J.Small a → b ≤ finiteOn v a) :
    KatetovBlass J Sacks.trace :=
  (Sacks.trace_iff_katetovBlass hj).mp (Sacks.trace_reduction hb hi hm)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    {W : Set (List Bool)} (hW : Positive Sacks.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, (generatedIdeal A).Small a ∧
      Positive Sacks.trace (Subtype.val '' (f ⁻¹' a : Set W)) :=
  (Sacks.no_trace_iff_positive (J := generatedIdeal A)
    ⟨ideal_proper_of_infinite_ad ha.1,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩).mp
    (fun h => small.not_ge (Sacks.continuum_le_of_reduction ha h)) W hW f
end SacksDomainConsumers

section MadEDConsumers
open MADTheory Invariants MeasureTheory

example {F : Set (ℕ → ℕ)} (h : F.Pairwise ED) {f : ℕ → ℕ} :
    MaximalOn (graphSlices F f) (graph f) ↔
      ∀ s : Set ℕ, s.Infinite → ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite :=
  mem_edTrace_iff_agreement h

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F) (s : ℕ → Set ℕ) (u : ℕ → ℕ → ℕ)
    (pos : ∀ i, ¬ InIdeal (graph '' F) (partialGraph (s i) (u i))) :
    ∃ g ∈ F, ∀ i, {n ∈ s i | u i n = g n}.Infinite := h.partial s u pos

example {F : Set (ℕ → ℕ)} (h : MaximalED F) :
    TrivialEDTrace F ↔ SetIdeal.Frechet (generatedIdeal (graph '' F)) :=
  (trivial_trace_iff_graph_nowhereMAD h.1).trans (nowhereMAD_iff_frechet (graph_ad h.1))

example {F : Set (ℕ → ℕ)} (h : F.Pairwise ED) (ha : AnalyticSet F)
    {X : Set (ℕ × ℕ)} (pos : ¬ InIdeal (graph '' F) X) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ g ∈ F, (Y ∩ graph g).Finite :=
  analytic_graph_escape h ha pos

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F) :
    MAD (withColumns F) ∧ ¬ AnalyticSet F :=
  ⟨vanDouwen_iff_graph_mad.mp h.vanDouwen,h.not_analytic⟩

example : ∃ F : Set (ℕ → ℕ), MaximalED F ∧ #F = 𝔠 ∧ ¬ MeasurableSet F := by
  obtain ⟨F,h,size⟩ := exists_vanDouwen
  exact ⟨F,maximalED_of_vanDouwen h,size,h.not_borel⟩

end MadEDConsumers

section StrongED
open MADTheory Invariants MeasureTheory

example (b : boundingNumber = 𝔠) {F : Set (ℕ → ℕ)} (ad : F.Pairwise ED) (lt : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ StronglyMADED D ∧ MAD (withColumns D) ∧ ¬ AnalyticSet D := by
  obtain ⟨D,sub,size,strong⟩ := stronglyMADED_extension b ad lt
  exact ⟨D,sub,size,strong,vanDouwen_iff_graph_mad.mp strong.vanDouwen,strong.not_analytic⟩

example (b : boundingNumber = 𝔠) :
    ∃ D : Set (ℕ → ℕ), #D = 𝔠 ∧ ∀ s : ℕ → Set ℕ, ∀ u : ℕ → ℕ → ℕ,
      (∀ i, AvoidsGraphs D (partialGraph (s i) (u i))) →
      ∃ g ∈ D, ∀ i, {n ∈ s i | u i n = g n}.Infinite := by
  obtain ⟨D,h,size⟩ := stronglyMADED_of_b_eq_c b
  exact ⟨D,size,h.partial⟩
end StrongED


section EDPerfect
open MADTheory MeasureTheory TopologicalSpace

example {F K : Set (ℕ → ℕ)} (sub : K ⊆ F) (an : AnalyticSet K)
    (unc : ℵ₀ < #K) : ¬ StronglyMADED F :=
  fun h => unc.not_ge (le_aleph0_iff_set_countable.mpr (h.analytic_subset_countable sub an))

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {X : Type} [TopologicalSpace X] [PolishSpace X] (large : ℵ₀ < #X)
    (f : X → ℕ → ℕ) (hf : Continuous f) (sub : range f ⊆ F) :
    ¬ Function.Injective f := by
  intro inj
  have small := le_aleph0_iff_set_countable.mpr (h.countable_range f hf sub)
  rw [mk_range_eq f inj] at small
  exact large.not_ge small
end EDPerfect

section BorelMEDConsumers
open MADTheory Invariants

example {f : ℕ → ℕ} (h : (BorelMED.tips f).Finite) :
    ∃ g, {n ∈ BorelMED.slots f | f n = BorelMED.code g n}.Infinite :=
  BorelMED.untangled h

example : ∃ E : (ℕ → ℕ) → (ℕ → ℕ), Measurable E ∧ Function.Injective E ∧
    (∀ f g, f ≠ g → {n | E f n = E g n}.Finite) ∧
    ∀ h : ℕ → ℕ, ∃ f, {n | h n = E f n}.Infinite :=
  ⟨BorelMED.modify,BorelMED.measurable_modify,BorelMED.modify_injective,
    fun _ _ ne => BorelMED.modify_ed ne,BorelMED.spanned⟩

example : ∃ F : Set (ℕ → ℕ), MeasurableSet F ∧ #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ f : ℕ → ℕ, ∃ g ∈ F, {n | f n = g n}.Infinite := by
  obtain ⟨F,hm,hb,hs⟩ := exists_borel_maximalED
  exact ⟨F,hb,hs,hm.1,hm.2⟩

end BorelMEDConsumers

section ClosedMEDConsumers
open MADTheory Invariants

example {F : Set (ℕ → ℕ)} (h : MeasurableSet F) :
    ∃ R : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed R ∧ (∀ x, x ∈ F ↔ ∃ y, (x,y) ∈ R) ∧
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z :=
  BorelMED.ClosedWitness.of_borel h

example {F : Set (ℕ → ℕ)} (h : MaximalED F) (hb : MeasurableSet F) :
    ∃ G : Set (ℕ → ℕ), IsClosed G ∧ G.Pairwise ED ∧ #G = #F := by
  obtain ⟨G,hc,hm,he⟩ := closed_lift_maximalED h hb
  exact ⟨G,hc,hm.1,he⟩

example : ∃ F : Set (ℕ → ℕ), IsClosed F ∧ #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ f : ℕ → ℕ, ∃ g ∈ F, {n | f n = g n}.Infinite := by
  obtain ⟨F,hc,hm,he⟩ := exists_closed_maximalED
  exact ⟨F,hc,he,hm.1,hm.2⟩

end ClosedMEDConsumers

section MadWeakTightConsumers
open MADTheory Invariants

example : ∃ S, ColumnSplitting S ∧ #S = R0.splittingNumber :=
  exists_minimum_columnSplitting

example {D : Set (Set ℕ)} (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (h : R0.splittingNumber ≤ boundingNumber) (s : ℕ → Set ℕ) :
    ∃ A, D ⊆ A ∧ MAD A ∧ ((∀ n, ¬ InIdeal A (s n)) →
      ∃ b ∈ A, b ⊆ (⋃ n, s n) ∧ {n | (s n ∩ b).Infinite}.Infinite) := by
  obtain ⟨A,hD,_,_,hm,_,hp⟩ := weakly_tight_separable_extension h ha hc
  exact ⟨A,hD,hm,hp s⟩

example (h : R0.splittingNumber = boundingNumber) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ CompletelySeparable A ∧ #A = 𝔠 := by
  obtain ⟨A,wt,cs,_,he⟩ := weakly_tight_of_s_le_b h.le
  exact ⟨A,wt,cs,he⟩

example (h : R0.splittingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨A,wt,_,hm,he⟩ := weakly_tight_of_s_le_b (h.le.trans almostDisjointness_bounds.1)
  exact ⟨A,wt,hm,he⟩

end MadWeakTightConsumers

section NoKatetovTopConsumers
open MADTheory Invariants SetIdeal

example (h : R0.splittingNumber ≤ boundingNumber) {B : Set (Set ℕ)} (hb : MAD B) :
    ∃ A, MAD A ∧ ∀ f : ℕ → ℕ, ∃ s, InIdeal A s ∧ ¬ InIdeal B (f ⁻¹' s) := by
  classical
  obtain ⟨A,_,_,hm,_,hk⟩ := exists_not_katetov_below h hb
  refine ⟨A,hm,fun f => ?_⟩
  by_contra! hn
  exact hk ⟨f,hn⟩

example {D : Set (Set ℕ)} (h : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (B : ℕ → Set (Set ℕ)) (hb : ∀ n, MAD (B n)) :
    ∃ A, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ #A = 𝔠 ∧
      ∀ n, ¬ Katetov (generatedIdeal A) (generatedIdeal (B n)) := by
  obtain ⟨A,sub,wt,cs,_,he,_,hn⟩ := avoid_katetov_targets h ha hc B
    (mk_nat.trans_le aleph0_le_continuum) hb
  exact ⟨A,sub,wt,cs,he,hn⟩

example (h : R0.splittingNumber ≤ boundingNumber) :
    ¬ ∃ B : Set (Set ℕ), MAD B ∧
      ∀ A : Set (Set ℕ), MAD A → Katetov (generatedIdeal A) (generatedIdeal B) :=
  no_katetov_top_of_s_le_b h

end NoKatetovTopConsumers

example {F : Set (ℕ → ℕ)} (h : MADTheory.TightED F) :
    MADTheory.VanDouwen F ∧ ¬ MeasureTheory.AnalyticSet F :=
  ⟨h.stronglyMADED.vanDouwen, h.stronglyMADED.not_analytic⟩

example {F : Set (ℕ → ℕ)} (h : MADTheory.TightED F) {ι : Type} [Countable ι]
    (v : ι → Set (ℕ × ℕ)) (hyp : ∀ i, MADTheory.EDTrees.TailEscapes F (v i)) :
    ∃ g ∈ F, ∀ i N, ∃ n ≥ N, (n, g n) ∈ v i :=
  h.stronglyMADED.relations v hyp

example (ma : MADTheory.EDMartin.SigmaCenteredMA) :
    ∃ D : Set (ℕ → ℕ), #D = 𝔠 ∧ MADTheory.TightED D ∧ Invariants.MaximalED D := by
  obtain ⟨D,_,size,h⟩ := MADTheory.tightED_of_martin (F := ∅) ma
    (by simp) (by simpa using (aleph0_pos.trans aleph0_lt_continuum :
      (0 : Cardinal.{0}) < 𝔠))
  exact ⟨D,size,h,h.maximal⟩
section CohenED
open MADTheory Forcing Forcing.EDNames

-- A literal countable binary Cohen preorder.
private abbrev BinaryCondition :=
  (OrderDual {s : Finset (ℕ × Bool) //
    ∀ n b c, (n,b) ∈ s → (n,c) ∈ s → b = c})

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → Completion BinaryCondition) (hw : ∀ i, PartitionName (w i))
    {p : Completion BinaryCondition} (pos : ∀ i, Positive F p (w i)) :
    ∃ g ∈ F, ∀ i, p ≤ agree (w i) g := by
  haveI : Countable BinaryCondition := by
    have hi : Function.Injective (fun r : BinaryCondition => (OrderDual.ofDual r).val) :=
      fun _ _ e => congrArg OrderDual.toDual (Subtype.ext e)
    exact hi.countable
  exact (EDNames.countable_tables BinaryCondition).preserves_strong cone_dense h w hw pos

example {I : Type} {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {v : ℕ → ℕ → Completion (Cohen.Poset I)} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName _ f.val) v) = ⊥ :=
  Cohen.preserves_maximal_ed h hv
end CohenED

section AddED
open Forcing Forcing.EDNames MADTheory

example {κ : Type} {F : Set (ℕ → ℕ)} (h : TightED F)
    {v : ℕ → ℕ → Completion (Cohen.Bits (κ × ℕ))} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName _ f.val) v) = ⊥ :=
  Cohen.binary_tables.preserves_maximal cone_dense h.stronglyMADED hv
end AddED
section AnalyticED
open Forcing Forcing.EDNames Invariants MADTheory

example : ∃ F : Set (ℕ → ℕ), IsClosed F ∧ MaximalED F ∧ #F = 𝔠 ∧
    ∃ w : ℕ → ℕ → Sacks.Algebra, PartitionName w ∧
      ∀ g ∈ F, tailValue different (checkName Sacks.Algebra g) w = ⊤ := by
  obtain ⟨F, hc, hm, size⟩ := exists_closed_maximalED
  exact ⟨F, hc, hm, size, analytic_destroyed_sacks hm hc.measurableSet.analyticSet⟩
end AnalyticED
section SacksED
open MADTheory Forcing Forcing.EDNames

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → Sacks.Algebra) (hw : ∀ i, PartitionName (w i))
    (p : Sacks.Algebra) (pos : ∀ i, Positive F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, agree (w i) g :=
  Sacks.preserves_strong_ed h w hw p pos
end SacksED

section SacksEDTrees
open Forcing Forcing.EDNames MADTheory
example {F : Set (ℕ → ℕ)} (h : TightED F)
    (w : ℕ → List ℕ → Sacks.Algebra) (p : Sacks.Algebra) (pos : ∀ i, PositiveTree F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, diagValue g (w i) :=
  Sacks.preserves_tight_ed h w p pos
end SacksEDTrees

section MadMillerED
open MADTheory Forcing Forcing.EDNames

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → MadMiller.Algebra) (hw : ∀ i, PartitionName (w i))
    (p : MadMiller.Algebra) (pos : ∀ i, Positive F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, agree (w i) g :=
  MadMiller.preserves_strong_ed h w hw p pos
end MadMillerED

section MadMillerEDTrees
open Forcing Forcing.EDNames MADTheory
example {F : Set (ℕ → ℕ)} (h : TightED F)
    (w : ℕ → List ℕ → MadMiller.Algebra) (p : MadMiller.Algebra) (pos : ∀ i, PositiveTree F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, diagValue g (w i) :=
  MadMiller.preserves_tight_ed h w p pos
end MadMillerEDTrees
section EDCategoryBound
open MADTheory MADTheory.EDCategory Invariants Invariants.Cichon
open Invariants.Localization SetIdeal

example {ι : Type} (h : #ι < covering category)
    (s : ι → Set ℕ) (hs : ∀ i, (s i).Infinite) (u : ι → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, {n ∈ s i | u i n = g n}.Infinite :=
  partialMatches_iff.mpr h s hs u

example {ι : Type} (h : #ι < Relational.dominating ED)
    (S : ι → Wide) : ∃ g, ∀ i, Hits g (S i).val :=
  wide_iff.mpr (h.trans_eq dominating_ED) S

example {ι : Type} (h : #ι = covering category) :
    ∃ S : ι → Wide, ∀ g, ∃ i, Avoid (S i).val g := by
  have bad := mt (wide_iff (ι := ι)).mp (not_lt.mpr h.ge)
  push Not at bad
  exact bad
end EDCategoryBound
section EDDestruction
open Invariants Forcing Forcing.EDDestruction

example {I : Type} [Nonempty I] :
    ∃ v : ℕ → ℕ → Random.Product.Algebra I, PartitionName v ∧
      ∀ F, MaximalED F → misses v F = ⊤ :=
  random.simultaneous

example (v : ℕ → ℕ → Mathias.Algebra)
    (h : ∀ F, MaximalED F → #F = edNumber → misses v F = ⊤) :
    allOld v = ⊤ := by
  rw [allOld_minimum]
  exact top_unique (le_iInf fun F => le_iInf fun hF => le_iInf fun e => (h F hF e).ge)
end EDDestruction
example (h : R0.splittingNumber ≤ MADTheory.almostDisjointnessNumber) :
    ∃ M, MADTheory.ShelahSaturated M ∧ ¬ MADTheory.CompletelySeparable M := by
  obtain ⟨A, hA, _⟩ := MADTheory.completely_separable_of_s_le_a h
  exact ⟨_, hA.shelahSaturated.insert_common 0⟩

example {A : Set (Set ℕ)} (ha : MADTheory.ShelahSaturated A) (ht : MADTheory.Tight A)
    (R : Set (Set ℕ)) (hr : #R < 𝔠) :
    ∃ M, A ∩ R ⊆ M ∧ MADTheory.CompletelySeparable M ∧ MADTheory.Tight M := by
  obtain ⟨f, _, keep, eq, cs⟩ := ha.rectify R hr
  refine ⟨range f, fun a h => ⟨⟨a, h.1⟩, keep ⟨a, h.1⟩ h.2⟩, cs, cs.1, fun s hs => ?_⟩
  obtain ⟨b, mem, hit⟩ := ht.2 s (fun n => mt (eq _).mpr (hs n))
  exact ⟨b, (eq _).mpr mem, hit⟩
example {B : Set (Set (Set ℕ))} (ha : ADFamily (⋃₀ B))
    (hc : ∀ D ∈ B, MADTheory.IsAnalyticFamily D) (hb : #B < Invariants.distributivityNumber) :
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace (⋃₀ B))) ∧
      SequentialSpace (TBE.PsiSpace.Franklin.adSpace (⋃₀ B)) := by
  have h := MADTheory.nowhereMAD_of_analytic_cover ha hc hb
  exact ⟨(TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD ha).mpr h,
    (TBE.PsiSpace.Franklin.adSpace_sequential_iff_nowhereMAD ha).mpr h⟩

example {A : Set (Set ℕ)} (hm : MAD A) :
    SequentialSpace (OnePoint (TBE.PsiSpace A)) ∧
      ¬ SequentialSpace (TBE.PsiSpace.Franklin.adSpace A) :=
  ⟨TBE.PsiSpace.Franklin.sequential hm.1.2,fun h => nowhereMAD_not_MAD hm.1
    ((TBE.PsiSpace.Franklin.adSpace_sequential_iff_nowhereMAD hm.1.2).mp h) hm⟩

example {A : Set (Set ℕ)} (hm : MAD A) {s : Set ℕ} (hs : ¬ InIdeal A s) :
    ∃ t ⊆ s, ∃ D E : Set (Set t), Disjoint D E ∧ MAD (D ∪ E) ∧
      NowhereMAD D ∧ NowhereMAD E := by
  obtain ⟨t,ht,_,hm',D,E,hd,he,hD,hE⟩ := MADTheory.Simon.partitionable_restriction hm hs
  exact ⟨t,ht,D,E,hd,he.symm ▸ hm',hD,hE⟩

example : ∃ A B : Set (Set ℕ), Disjoint A B ∧ MAD (A ∪ B) ∧
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace A)) ∧
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace B)) ∧
    ¬ FrechetUrysohnSpace (OnePoint (TBE.PsiSpace A) × OnePoint (TBE.PsiSpace B)) := by
  obtain ⟨A,B,hd,hm,hA,hB⟩ := MADTheory.Simon.exists_partitioned_mad
  exact ⟨A,B,hd,hm,(TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD hA.1).mpr hA,
    (TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD hB.1).mpr hB,
    TBE.PsiSpace.Franklin.product_not_frechet hm⟩
section MadSpectrumLimits
open MADTheory

example {κ : Cardinal.{0}} (h : κ.IsSingular)
    (hl : sSup (madCardinals ∩ Iio κ) = κ) : κ ∈ madCardinals :=
  spectrum_singular_limit h hl

example {A : Set (Set ℕ)} (ha : MAD A) (k : A → Cardinal.{0}) (hk : ∀ a, k a ∈ madCardinals) :
    ∃ M, MAD M ∧ ∀ a : A, ¬ InIdeal M a.val ∧ MAD (traceFamily M a.val) ∧
      #(traceFamily M a.val) = k a :=
  spectrum_local ha k hk

end MadSpectrumLimits
section PsiNormality
open TBE TBE.PsiSpace

example {A : Set (Set ℕ)} (hm : MAD A) : ¬ NormalSpace (PsiSpace A) :=
  not_normal_of_mad hm

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : NormalSpace (PsiSpace A)) : (2 : Cardinal) ^ #A = 𝔠 ∧ NowhereMAD A :=
  ⟨normal_power ha h,normal_nowhereMAD ha.2 h⟩

end PsiNormality

section PsiQSets
open TBE TBE.PsiSpace

example {κ : Cardinal.{0}} (hk : ℵ₀ < κ) :
    (∃ A, ADFamily A ∧ NormalSpace (PsiSpace A) ∧ #A = κ) ↔
      ∃ X, QSet X ∧ #X = κ :=
  normal_iff_qSet_card hk

example {X : Set (ℕ → Bool)} (h : QSet X) :
    ADFamily (Branch.family X) ∧ NormalSpace (PsiSpace (Branch.family X)) :=
  ⟨Branch.ad X,Branch.normal_of_gdelta h.2⟩

end PsiQSets
section MadCommonLower
open MADTheory SetIdeal

example {ι : Type} {B : ι → Set (Set ℕ)} (ht : #ι ≤ 𝔠) (hb : ∀ i, MAD (B i)) :
    ∃ U : Set (Set ℕ), MAD U ∧ #U = 𝔠 ∧ ∀ i, Katetov (generatedIdeal U) (generatedIdeal (B i)) := by
  obtain ⟨U,h,e,p⟩ := mad_common_lower B ht hb
  exact ⟨U,h,e,fun i => (p i).2.katetov⟩

end MadCommonLower

section MadDescent
open MADTheory SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ B : Set (Set ℕ), MAD B ∧ Katetov (generatedIdeal B) (generatedIdeal A) ∧
      ¬ Katetov (generatedIdeal A) (generatedIdeal B) := by
  obtain ⟨B,h,_,r,g⟩ := mad_strict_refinement ha
  exact ⟨B,h,⟨id,r.identity ha⟩,g.2⟩

end MadDescent

open Forcing MADTheory in
example {B : Type} [CompleteBooleanAlgebra B] {A : Set (Set ℕ)}
    {P : Set ℕ → Set (Set ℕ)} (h : MAD A) (hp : ∀ a ∈ A, MaximalOn (P a) a) :
    (∀ v : ℕ → B, InfiniteName v →
      (⨅ a : refinement A P, finiteOn v a.val) = ⊥) ↔
      (∀ v : ℕ → B, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) ∧
        ∀ a ∈ A, PreservesOn (⊤ : B) (P a) a := by
  rw [← preservesOn_top_iff,preservesOn_refinement_iff h.1.2
    (fun a ha => (hp a ha).2.1),preservesOn_top_iff]

open Forcing MADTheory in
example {A : Set (Set ℕ)} {P : Set ℕ → Set (Set ℕ)} (h : MAD A)
    (hp : ∀ a ∈ A, MaximalOn (P a) a) (hf : ∀ a ∈ A, (P a).Finite) :
    CohenIndestructible (refinement A P) ↔ CohenIndestructible A := by
  simp only [CohenIndestructible,refinement_mad h hp,h,true_and,← preservesOn_top_iff]
  exact preservesOn_finite_refinement h.1.2 hp hf
example {A : Set (Set ℕ)} (h : MADTheory.Tight A)
    {T : Set (List ℕ)} (ht : MADTheory.PositiveBranching A T) :
    ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧ ¬ InIdeal A (range x) :=
  (MADTheory.PlusRamsey.of_tight h).2 _ ht

example (h : MADTheory.almostDisjointnessNumber < Invariants.dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ MADTheory.PlusRamsey A := by
  obtain ⟨A,hA,_,h⟩ := MADTheory.PlusRamsey.exists_of_a_lt_d h
  exact ⟨A,hA,h⟩


example : ∃ X : MADTheory.SIndex → Set ℕ,
    MADTheory.PositiveSplitters (range X) ∧ MADTheory.PlusRamsey.TreeSplitting (range X) :=
  MADTheory.PlusRamsey.joint_tree_splitters

example {p : MADTheory.PlusRamsey.Chart} {U : Set (Set ℕ)}
    (hp : p.Rising) (hs : #U < Invariants.dominatingNumber)
    (h : ∀ a ∈ U, p.Thin a) :
    ∃ q : MADTheory.PlusRamsey.Chart, q.Refines p ∧ ∀ y, q.Through y →
      ¬ InIdeal U (range y) :=
  MADTheory.PlusRamsey.Chart.avoid hp hs (fun a ha => (h a ha).small)

example {A : Set (Set ℕ)} {T : Set (List ℕ)} (cs : MADTheory.CompletelySeparable A)
    (pr : MADTheory.PlusRamsey A) (h : MADTheory.PositiveBranching A T) :
    ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧ #{a ∈ A | a ⊆ range x} = 𝔠 :=
  MADTheory.PlusRamsey.continuum_branch cs pr h
example : SetIdeal.Tall SetIdeal.dyadicWidth ∧ SetIdeal.FSigma SetIdeal.dyadicWidth :=
  ⟨SetIdeal.dyadic_tall, SetIdeal.dyadic_fsigma⟩
example : SetIdeal.Tall Forcing.Sacks.trace := Forcing.Sacks.tall_trace
example : SetIdeal.Tall SetIdeal.wtIdeal := SetIdeal.tall_wt
section MadRefinement
open MADTheory SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ E : Set (Set (Set ℕ)), #E = 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ U ∈ E, MAD U ∧ Katetov (generatedIdeal U) (generatedIdeal A) := by
  obtain ⟨E,e,p,h⟩ := katetov_antichain_below ha
  exact ⟨E,e,p,fun U m => ⟨(h U m).1,(h U m).2.2.2⟩⟩

end MadRefinement

section KatetovCardinals
open MADTheory MADTheory.KatetovCones

example {A : Set (Set ℕ)} (ha : MAD A) :
    #(above A) = 2 ^ #A ∧ #(below A) = 2 ^ 𝔠 :=
  ⟨(upper_and_equivalence_size ha).2,below_size ha⟩

end KatetovCardinals

section MadKatetovIncomparable
open MADTheory Invariants

example {A : Set (Set ℕ)} (h : boundingNumber = 𝔠) (ha : MAD A) :
    ∃ B, MAD B ∧ KatetovIncomparable B A := incomparable_of_b_eq_c h ha

end MadKatetovIncomparable

section MadAntichain
open MADTheory Invariants

example (h : R0.splittingNumber ≤ boundingNumber) :
    ∃ E : Set (Set (Set ℕ)), #E = Order.succ 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ A ∈ E, MAD A ∧ #A = 𝔠 := katetov_antichain_of_s_le_b h

end MadAntichain
section MadStarOrder
open MADTheory SetIdeal

example {A B : Set (Set ℕ)} (t : KatetovStar A B) (h : ⋃₀ A = Set.univ) :
    Katetov (generatedIdeal A) (generatedIdeal B) :=
  t.katetov h

end MadStarOrder

section PsiTopOrder
open TBE.PsiSpace MADTheory SetIdeal

example {A B : Set (Set ℕ)} (ha : MAD A) (hb : MAD B)
    (h : PsiBelow A B) : Katetov (generatedIdeal A) (generatedIdeal B) :=
  h.katetov ha hb

end PsiTopOrder
section PsiRemainder
open TBE.PsiSpace MADTheory

example {A : Set (Set ℕ)} (h : MAD A) (c : IsConnected (remainder A))
    (B : Set A) (D : Set ℕ) (p : Partitions B D) (pos : ¬ InIdeal A D) :
    InIdeal A Dᶜ :=
  ((no_partitioner_iff_connected h).mp c B D p).resolve_left pos

end PsiRemainder
section MadLuzin
open MADTheory

example : ∃ A : Set (Set ℕ), #A = ℵ₁ ∧ InseparableAD A ∧ ¬ AntiLuzin A := by
  obtain ⟨A,e,h⟩ := Luzin.exists_inseparable
  exact ⟨A,e,h,h.not_anti⟩

end MadLuzin

section PsiLuzin
open TBE TBE.PsiSpace MADTheory

example {A : Set (Set ℕ)} {f : Luzin.Index → Set ℕ}
    (hf : Luzin.Star f) (sub : range f ⊆ A) : ¬ NormalSpace (PsiSpace A) :=
  not_normal_of_inseparable sub hf.sequence.inseparable

example (X : Set (ℕ → Bool)) : AntiLuzin (Branch.family X) := Branch.antiLuzin X

end PsiLuzin

open MADTheory.BranchFans in
example {A : Set (Set ℕ)} (ha : ADFamily A) (hs : seed ⊆ A) (hb : branches ⊆ A) :
    ¬ MADTheory.PlusRamsey A := not_ramsey ha hs hb


open MADTheory in
example (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ PlusRamsey A ∧
      (∀ J : SetIdeal ℕ, SetIdeal.Admissible J → SetIdeal.FSigma J → ¬ SetIdeal.SmallFamily J A) := by
  obtain ⟨A,ha,hl,hn⟩ := laflamme_not_plus_ramsey_ch h
  exact ⟨A,ha,hn,laflamme_iff.mp hl⟩


open MADTheory in
example {A : Set (Set ℕ)} (hp : PairSeparators A) (ha : ADFamily A) :
    NowhereMAD A := hp.nowhere ha


open MADTheory in
example (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ ¬ PlusRamsey A := by
  obtain ⟨A,_,hw,hn⟩ := weakly_tight_not_plus_ramsey_ch h
  exact ⟨A,hw,hn⟩
open Forcing in
example :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ ¬ MADTheory.PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Sacks.Destroys (generatedIdeal A) p ↔ BranchCodes.AddsReal p :=
  BranchCodes.zfc

open MADTheory Forcing in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ ¬ MADTheory.PlusRamsey A ∧
      Forcing.MadBounding.Survives Forcing.Sacks.Algebra A ∧
      Forcing.MadBounding.Survives Forcing.Random.Algebra A :=
  Forcing.MadBounding.sacks_random_ch ch
example {J : SetIdeal ℕ} (h : J.FSigma) (p : J.Admissible) :
    ¬ SetIdeal.Katetov SetIdeal.densityZero J :=
  h.not_densityZero p
section Mrowka
open TBE.PsiSpace MADTheory

example : ∃ A, MAD A ∧ #A = 𝔠 ∧
    ∀ (S : Set A) (D : Set ℕ), Partitions S D → S.Finite ∨ (Sᶜ : Set A).Finite := by
  obtain ⟨A,⟨h,⟨x,m⟩⟩,sz⟩ := exists_mrowka
  refine ⟨A,h,sz,(connected_iff_no_split h).mp ?_⟩
  rw [m]
  exact isConnected_singleton

end Mrowka
open TBE in
example {p : FreeUltra} {A : Set (Set ℕ)} (ham : MAD A) (hs : #A < p.pseudoNumber) :
    PPseudocompact p (PsiSpace A) :=
  Exp.pPseudo_iff.mp (PsiSpace.pPseudo_of_lt_internal ham hs)

open TBE in
example {p : FreeUltra} {A : Set (Set ℕ)} (hr : (𝔠 : Cardinal.{0}).IsRegular)
    (hb : p.ChainBase 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ B, A ⊆ B ∧ MAD B ∧ Pseudocompact (Exp (PsiSpace B)) :=
  PsiSpace.hyperspace_extension_of_internal (p.simple_iff.mpr ⟨hr,hb⟩) ha hc
open MADTheory.TraceTest in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ MemberTight A ∧ ¬ R0.FinIntersecting A := by
  obtain ⟨f,_,hm,ht,_,hk,_⟩ := tight_clubs_ch ch
  exact ⟨_,hm,ht,by simpa only [image_univ] using hk univ IsClub.univ⟩
open Forcing Forcing.MadCohenTraces in
example {A : Set (Set ℕ)} {C : FinSequence ℕ} (hf : MADTheory.TraceTest.Full C A)
    (v : ℕ → Completion (Cohen.Poset (ℕ × ℕ))) :
    infiniteValue v ⊓ centeredValue C A v = ⊥ :=
  cohen hf v
open MADTheory MADTheory.ShelahPlate Invariants in
example (a : almostDisjointnessNumber < R0.splittingNumber)
    (p : HasP) : ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  shelah_theorem30 a p

open MADTheory MADTheory.ShelahPlate Invariants in
example (p : almostDisjointnessNumber < R0.splittingNumber → HasP)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  complete_under_P p hb hc
open MADTheory MADTheory.ShelahPlate Invariants in
open scoped Ordinal in
example (l : R0.splittingNumber < ℵ_ ω) {B : Set (Set ℕ)}
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_below_aleph_omega l hb hc
section PositiveReservoirs
open Forcing Forcing.HappyMathias MADTheory

example {A : Set (Set ℕ)} (h : MAD A) :
    InfiniteName (points (generatedIdeal A)) ∧
      ∀ a ∈ A, finiteOn (points (generatedIdeal A)) a = ⊤ :=
  ⟨infiniteValue_iff.mp (positive_mad h).1,(positive_mad h).2.1⟩

example {J : SetIdeal ℕ} (hj : J.Admissible) (hu : J.IsUltrafilterDual)
    (hs : SetIdeal.Selective J.dual) {B : Type} [CompleteBooleanAlgebra B] (x : ℕ → B)
    (hi : InfiniteName x) (hm : ∀ a, J.Small a → finiteOn x a = ⊤) :
    genericValue J x = ⊤ :=
  top_unique (of_pseudointersection ((SetIdeal.happy_iff_selective hj hu).mpr hs)
    hu (infiniteValue_iff.mpr hi).ge (fun a ha => (hm a ha).ge))

end PositiveReservoirs
section PositiveMaster
open Forcing MADTheory

example {A : Set (Set ℕ)} (h : MAD A) :
    CCC (MadMathias.Poset A univ) ∧
    ProperOnClub (HappyMathias.Condition (generatedIdeal A)) ∧
      ¬ CCC (HappyMathias.Condition (generatedIdeal A)) :=
  ⟨(MadMathias.sigmaCentered A univ).sigmaLinked.knaster.ccc,
    HappyMathias.proper_not_ccc h.1⟩

end PositiveMaster

section HappyRapid
open Forcing Forcing.HappyMathias MADTheory

example {A : Set (Set ℕ)} (h : MAD A) {B : Type} [CompleteBooleanAlgebra B]
    (x y : ℕ → B) {b : B} (g : b ≤ genericValue (generatedIdeal A) y)
    (i : b ≤ infiniteValue x) (s : b ≤ subsetValue x y) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ f, b ≤ leStar (checkName B f) v :=
  (rapid_subsets (generated_happy h.1) g i s).2

end HappyRapid
section RamseyTests
open Forcing Forcing.HappyMathias

example {J : SetIdeal ℕ} (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.MeetsTallGaunt ↔ ∀ (x y : ℕ → Completion (Condition J)),
      genericValue J x ⊓ infiniteValue y ⊓ subsetValue y x ≤ genericValue J y :=
  (SetIdeal.happy_iff_meets_tall_gaunt hj hu).symm.trans (happy_iff_hereditary hj hu)

example {A : Set (Set ℕ)} (ha : MeasureTheory.AnalyticSet (MADTheory.adCodes A)) :
    MeasureTheory.AnalyticSet (SetIdeal.codes (generatedIdeal A)) :=
  MADTheory.analytic_generated ha

end RamseyTests
section AnalyticPEnvelope
open SetIdeal MeasureTheory

example {J : SetIdeal ℕ} (hj : Admissible J) (h : FiniteSquareLike J)
    (I : SetIdeal ℕ) (hi : Admissible I) (a : AnalyticSet (codes I)) (p : PIdeal I) :
    ¬ KatetovBlass J I :=
  (noPEnvelope_iff_katetovBlass hj).mp h.noPEnvelope I hi a p

end AnalyticPEnvelope
section SquareRandomSacks
open SetIdeal MADTheory Forcing

example {A : Set (Set ℕ)} (ha : MAD A) (n : NoPEnvelope (generatedIdeal A))
    (v : ℕ → Sacks.Algebra) (hv : ⊤ ≤ infiniteValue v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Sacks.preserves_noP_mad ha.1 n (le_top.trans hv) (fun a m => iInf_le _ (⟨a,m⟩ : A))

example {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] {A : Set (Set ℕ)}
    (h : FiniteSquareLike (generatedIdeal A))
    (v : ℕ → Completion (Random.Poset μ)) (hv : ⊤ ≤ infiniteValue v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Random.square_preserves_mad h (le_top.trans hv) (fun a m => iInf_le _ (⟨a,m⟩ : A))

end SquareRandomSacks
section MadRandomTrace
open SetIdeal MADTheory Forcing

example {A : Set (Set ℕ)} (ad : R0.AlmostDisjoint A)
    (h : NoPEnvelope (generatedIdeal A))
    (W : Set (List Bool)) (big : Positive Random.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, InIdeal A a ∧ Positive Random.trace (Subtype.val '' (f ⁻¹' a)) :=
  Random.hit_test (J := generatedIdeal A) (fun _ _ i m =>
    Random.noP_orthogonal_bot h i m) (generated_admissible ad) W big f
end MadRandomTrace

open InfinitaryCombinatorics Forcing Cardinal in
example (add : SetIdeal.additivity Invariants.Cichon.nullIdeal = 𝔠) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = 𝔠 ∧
      (∀ v : ℕ → Forcing.Random.Algebra, Forcing.InfiniteName v →
        (⨅ a : A, Forcing.finiteOn v a.val) = ⊥) ∧
      ∃ w : ℕ → Forcing.MadMiller.Algebra, Forcing.InfiniteName w ∧
        (⨅ a : A, Forcing.finiteOn w a.val) ≠ ⊥ := by
  obtain ⟨A,h,sz,keep,lose⟩ := Forcing.Random.MillerSeparation.separation add
  exact ⟨A,h,sz,fun v hv => keep v _ (le_top.trans (Forcing.infiniteValue_iff.mpr hv).ge)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A)),lose⟩
open Forcing MADTheory in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ SetIdeal.StronglyTight (generatedIdeal A) ∧
      ∃ x : ℕ → Random.Algebra, InfiniteName x ∧ (⨅ a : A, finiteOn x a.val) = ⊤ := by
  obtain ⟨A,mad,strong,_,inf,avoid,_⟩ := strong_random_ch ch
  exact ⟨A,mad,strong,Random.Harmonic.name,inf,avoid⟩
namespace CheckMadMathiasEDTrees

section MathiasED
open Forcing Forcing.MadMathias Forcing.EDDestruction SetIdeal

example {F : Filter ℕ} [F.NeBot] (hf : F ≤ Filter.cofinite)
    (h : (ofFilter F).FinRamsey) :
    GroundGuess (generators F) ∧ NoDominating (generators F) := by
  have tests := filter_ed_tests hf
  have no := tests.2.1.mpr h
  exact ⟨tests.2.2.mp no,no.noDominating (proper_filter hf)⟩

example {A : Set (Set ℕ)}
    (bad : ¬ (generatedIdeal A).FinSelective) :
    ∃ v : ℕ → ℕ → Completion (Poset A Set.univ), PartitionName v ∧ allOld v = ⊤ :=
  (value_like A).adds_ed bad

end MathiasED

end CheckMadMathiasEDTrees

section MadConstructions
open MADTheory Invariants

-- Arbitrary analytic family, arbitrary positive set, literal containment.
example {A : Set (Set ℕ)} (ha : ADFamily A)
    (han : MeasureTheory.AnalyticSet {z : ℕ → Bool | {n | z n = true} ∈ A})
    {s : Set ℕ} (hs : ¬ ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ A ∧
      (s \ ⋃ a ∈ F, a).Finite) :
    ∃ t ⊆ s, t.Infinite ∧ (∀ a ∈ A, (t ∩ a).Finite) ∧ t ∉ A ∧ ADFamily (insert t A) := by
  obtain ⟨t,ht,hi,ho⟩ := (analytic_nowhereMAD ha han).2 s hs
  exact ⟨t,ht,hi,ho,fun h => hi (by simpa using ho t h),ad_insert_orthogonal ha hi ho⟩

-- Independent closed-projection input and the original maximality predicate.
example {A : Set (Set ℕ)} (ha : A.Infinite) (had : ADFamily A)
    (T : Set ((ℕ → Bool) × (ℕ → ℕ))) (ht : IsClosed T)
    (hp : ∀ z, {n | z n = true} ∈ A ↔ ∃ y, (z,y) ∈ T) :
    ¬ ∀ t : Set ℕ, t.Infinite → ∃ a ∈ A, (t ∩ a).Infinite := by
  have han := (adCodes_analytic_iff_closed_projection (A := A)).mpr ⟨T,ht,hp⟩
  exact fun h => not_mad_of_analytic han ⟨⟨ha,had⟩,h⟩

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

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    FamilyValues (Completion Hechler.Poset) ℵ₁ :=
  (Stem.invariants_ch (· ≤ ·) ch).2.2

example (d : dominatingNumber = 𝔠) :
    DominatingValue PartitionName PartitionName
      (leStar (B := Completion EventuallyDifferent.Poset)) 𝔠 :=
  EventuallyDifferent.sigmaFrechet.dominating_continuum
    (Stem.sigmaCentered _).sigmaLinked.knaster.ccc (Stem.size _) d

example (b : boundingNumber = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := MadMiller.Algebra)) ℵ₁ :=
  MadMiller.bounding_one b

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    SplittingValues (Completion Mathias.Poset) ℵ₁ :=
  (Mathias.invariants_ch ch).2

example : ∃ v : ℕ → ℕ → Mathias.Algebra, PartitionName v ∧
    ∀ f, leStar (checkName Mathias.Algebra f) v = ⊤ := Mathias.dominates

example : InfiniteName Mathias.generic ∧
    ∀ X, splits Mathias.generic (checkSubset Mathias.Algebra X) = ⊥ :=
  ⟨Mathias.infinite,Mathias.unsplit⟩

example : PartitionName MadMiller.digit ∧
    ∀ f, leStar MadMiller.digit (checkName MadMiller.Algebra f) = ⊥ :=
  ⟨MadMiller.digit_name,MadMiller.digit_unbounded⟩

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    FamilyValues MadMiller.Algebra ℵ₁ ∧ FamilyValues Mathias.Algebra ℵ₁ :=
  ⟨MadMiller.families_ch ch,Mathias.families_ch ch⟩

end FiniteStemConsumers

section LongLimitConsumers
open InfinitaryCombinatorics.Forcing

example {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
    {P : I → Type} [∀ i, Preorder (P i)]
    {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
    (h : LongLimit e) (reg : Order.cof I = #I) (proper : ∀ i, ProperOnClub (P i))
    (size : ∀ i, #(P i) ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (regular : (#I).IsRegular)
    (fresh : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar v (liftName (e i) w) = ⊥) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    LongContinuumValue B #I :=
  h.unbounded_steps reg proper size ch regular fresh

example {P : Type} [Preorder P] (v : ℕ → ℕ → Completion P) (hv : PartitionName v) :
    leStar RelativeMiller.digit (liftName RelativeMiller.projection.embed v) = ⊥ :=
  RelativeMiller.unbounded hv

example {P : Type} [Preorder P] :
    (∃ w : ℕ → ℕ → Completion (RelativeMathias.Stage P), PartitionName w ∧
      ∀ v, PartitionName v → leStar (liftName RelativeMathias.projection.embed v) w = ⊤) ∧
    (∀ x : ℕ → Completion P, splits RelativeMathias.generic
      (RelativeMathias.projection.embed ∘ x) = ⊥) :=
  ⟨RelativeMathias.dominates,RelativeMathias.unsplit⟩

end LongLimitConsumers

section IteratedStemConsumers
open InfinitaryCombinatorics.Forcing Invariants
open InfinitaryCombinatorics.Forcing.StemIteration

variable {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀ < κ) (pow : κ ^ ℵ₀ = κ)
include reg unc pow

example : ∃ C : Presentation κ.ord.ToType (· ≤ ·), C.ContinuumValue ∧
    BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ ∧
    DominatingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ ∧
    MADValue C.Algebra κ := by
  obtain ⟨C,c,shared,b,a⟩ := hechler_values reg unc pow
  exact ⟨C,c,b,shared.1,a⟩

example : ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧
    TailPair C.Algebra different κ κ ∧ UltraValue C.Algebra κ := by
  obtain ⟨C,c,shared,pair,_⟩ := ed_values reg unc pow
  exact ⟨C,c,pair,shared.2.2.1⟩

end IteratedStemConsumers

section EDIterationConsumers
open InfinitaryCombinatorics.Forcing Invariants
open InfinitaryCombinatorics.Forcing.StemIteration

example {κ : Cardinal.{0}} (reg : κ.IsRegular) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ)
    (b : boundingNumber = ℵ₁) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ ∧
      DominatingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ := by
  obtain ⟨C,c,low,shared,_⟩ := ed_separation reg big pow b
  exact ⟨C,c,low,shared.1⟩

example {κ : Cardinal.{0}} (reg : κ.IsRegular) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·),
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ ∧
      DominatingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) ℵ₁ ∧
      BoundingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) κ := by
  obtain ⟨C,_,b,s,_,shared,_⟩ := ed_coordinate_values reg (aleph0_lt_aleph_one.trans big) pow
  exact ⟨C,b,s,shared.2.1⟩

end EDIterationConsumers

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

section RandomCohenConsumers
open InfinitaryCombinatorics.Forcing

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName
      (tailValue (B := RandomCohen.Algebra I Unit) (caught id)) #I :=
  (RandomCohen.localization_values (J := Unit) (h := id) big pow
    (mk_unit.le.trans (one_le_aleph0.trans (aleph0_lt_aleph_one.le.trans big)))
    (fun i => ⟨i+1,fun _ l => l⟩)).2

example {I : Type} (pow : #I ^ ℵ₀ = #I) (strict : ℵ₁ < #I) :
    ∃ κ μ : Cardinal, κ < μ ∧
      BoundingValue PartitionName PartitionName (leStar (B := RandomCohen.Algebra I I)) κ ∧
      DominatingValue PartitionName PartitionName (leStar (B := RandomCohen.Algebra I I)) μ :=
  ⟨_,_,strict,RandomCohen.baire_values strict.le pow⟩

end RandomCohenConsumers

section PredictionConsumers
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Invariants.Cichon

example : additivity nullIdeal ≤ evasionNumber ∧
    covering category ≤ predictionNumber :=
  ⟨Prediction.evasion_bounds.2.1,(le_max_left _ _).trans Prediction.prediction_bounds.1⟩

example (s : ℕ → Predictor) : ∃ x, ∀ i, ¬ Predicts x (s i) := by
  obtain ⟨x,h⟩ := Prediction.countable_evadable (Set.countable_range s)
  exact ⟨x,fun i => h _ (Set.mem_range_self i)⟩

end PredictionConsumers

section PredictionNameConsumers
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.Forcing

example (x : ℕ → ℕ) (p : Predictor) :
    predictsValue (checkName Prop x) (checkPredictor Prop p) = ⊤ ↔ Predicts x p :=
  predicts_check x p

example {I : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    (J : Type) (small : #J < #I) (p : J → PredictorCode (Cohen.Algebra I))
    (valid : ∀ j, PredictorName (p j)) :
    ∃ x, PartitionName x ∧ ∀ j, predictsValue x (p j) = ⊥ :=
  (Cohen.prediction_values big pow).2.2 J small p valid

end PredictionNameConsumers

section RandomPredictionConsumers
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Invariants

example : ∃ I : Type, dominatingNumber < #I ∧
    DominatingValue PartitionName PartitionName (leStar (B := Random.Product.Algebra I))
      dominatingNumber ∧
    DominatingValue PartitionName PredictorName
      (predictsValue (B := Random.Product.Algebra I)) #I := by
  obtain ⟨I,_,lt,_,_,_,_,_,d,_,v⟩ := Random.Product.prediction_separation
  exact ⟨I,lt,d,v⟩

end RandomPredictionConsumers

section SacksConsumers
open InfinitaryCombinatorics.Forcing

example : SacksProperty Sacks.Algebra ∧ ¬ CCC Sacks.Poset :=
  ⟨Sacks.sacks,Sacks.not_ccc⟩

example {X : Type} [Preorder X] (big : ℵ₀ < Order.cof X)
    (v : ℕ → X → Sacks.Algebra) (hv : PartitionName v) :
    (⨅ x, ⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ :=
  Sacks.no_countable_cofinal hv big

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    DominatingValue PartitionName PartitionName (leStar (B := Sacks.Algebra)) ℵ₁ :=
  (Sacks.ch_values ch).2

end SacksConsumers

section MasterConsumers
open InfinitaryCombinatorics.Forcing

example : ProperOnClub Sacks.Poset ∧ ¬ CCC Sacks.Poset :=
  ⟨Sacks.properOnClub,Sacks.not_ccc⟩

example {P X : Type} [Preorder P] (proper : ProperOnClub P) (big : ℵ₀ < #X)
    (v : ℕ → X → Completion P) (hv : PartitionName v) : (⨅ x, ⨆ n, v n x) = ⊥ :=
  proper.no_collapse hv big

end MasterConsumers

section StationaryConsumers
open InfinitaryCombinatorics.Forcing

example {X : Type} {S : Set (Set X)} (hs : CountableStationary S)
    (v : (Finset X × ℕ) → X → Sacks.Algebra) (hv : PartitionName v) :
    (⨆ A : S, ⨅ s : Finset X, ⨅ _ : (s : Set X) ⊆ A.val,
      ⨅ n, event (v (s,n)) (· ∈ A.val)) = ⊤ :=
  preservesStationary_iff_value.mp Sacks.properOnClub.preserves_stationary S hs v hv

example {P : Type} [Preorder P] (h : PreservesStationary P (P ⊕ Set P)) (X : Type) :
    PreservesStationary P X :=
  (properOnClub_of_stationary h).preserves_stationary

end StationaryConsumers

section ProperProjectionConsumers
open InfinitaryCombinatorics.Forcing

example : ProperOnClub (Sacks.Poset × Hechler.Poset) :=
  (Stem.sigmaCentered (· ≤ ·)).sigmaLinked.proper_product_iff.mpr Sacks.properOnClub

example {P Q : Type} [Preorder P] [Preorder Q] {π : Q → P} (proj : IsProjection π)
    (proper : ProperOnClub Q) : ProperOnClub P :=
  proper.of_embedding proj.injective

end ProperProjectionConsumers

namespace InfinitaryCombinatorics
open Set Cardinal

-- Undeterminacy on an AD ideal forces maximality, not just AD.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (hu : ¬ SetIdeal.Laflamme.Determined (generatedIdeal A)) :
    MAD A := by
  exact ((MADTheory.game_undetermined_iff_ss ha).mp hu).mad ha
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal

-- A Borel ideal is SS exactly when it contains an isomorphic
-- copy of the Fubini square, not merely a Katětov reduction.
example {J : SetIdeal ℕ} (hj : SetIdeal.Admissible J)
    (hb : MeasurableSet (SetIdeal.codes J)) :
    SetIdeal.ShelahSteprans J ↔ SetIdeal.CopyBelow SetIdeal.finiteSquare J := by
  rw [SetIdeal.Laflamme.borel_ss_iff hj hb]
  exact ⟨fun h => SetIdeal.finiteSquare_copy_of_not_weakP hj.1
    (fun hw => hw.not_finiteSquare h),fun h => h.kb.katetov⟩
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal MADTheory Forcing

-- Specializing the weaker trace hypothesis to every AD-generated target.
example {J : SetIdeal ℕ} (hj : Admissible J) (ht : Tall J)
    {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (bad : ¬ Katetov J (generatedIdeal A)) :
    Nonempty (PMadIn.Condition J) ∧ PMadIn.GenericMAD J ∧
      ∀ v : ℕ → ℕ → PMadIn.Algebra J, PartitionName v →
        PMadIn.fails (generatedIdeal A) v = ⊤ := by
  obtain ⟨p,_⟩ := PMadIn.seed (A := ∅) hj ht ⟨by simp,by simp⟩ (by simp [SmallFamily]) countable_empty
  exact ⟨⟨p⟩,PMadIn.generic_mad ht,fun _ hv =>
    PMadIn.every_name (generated_admissible ha) (generated_allTracesWeakP ha.2) bad hv⟩

-- Ground-universe conclusion for a prescribed seed, including finite seeds.
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) {I J : SetIdeal ℕ}
    (hj : Admissible J) (ht : Tall J) (hi : Admissible I)
    (h : NowhereSS I) (bad : ¬ Katetov J I) {A : Set (Set ℕ)}
    (ha : ADFamily A) (hs : SmallFamily J A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ SmallFamily J D ∧ ¬ Katetov (generatedIdeal D) I :=
  PMadIn.extend_ch ch hj ht hi h bad ha hs hc
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory SetIdeal

-- Every such family is a counterexample to the corresponding finite-to-one reduction.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ M : Set (Set ℕ), A ⊆ M ∧ MAD M ∧ ¬ KatetovBlass (generatedIdeal M) Conv.ideal := by
  obtain ⟨M,h,hm,hn⟩ := Conv.extension ha hc
  exact ⟨M,h,hm,fun r => hn r.katetov⟩

example : ∃ M : Set (Set ℕ), MAD M ∧ ¬ Katetov (generatedIdeal M) Conv.ideal :=
  Conv.exists_mad
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory SetIdeal Invariants.Cichon
example {A : Set (Set ℕ)} (ha : MAD A) (hc : #A < covering category) :
    BlockSS A ↔ SS A := (blockSS_agree ha.1.1 hc).1

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory
example {A : Set (Set ℕ)} {b : ℕ → Set ℕ} (ha : MAD A) (hb : BlockSeq b)
    (h : ∀ W : Set ℕ, W.Infinite → ¬ InIdeal A (⋃ i ∈ W, b i)) (n : ℕ) :
    {i | (b i).ncard ≤ n}.Finite :=
  (noCapture_iff.mpr h).width ha hb n

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal MADTheory.BlockDensity
example {A : Set (Set ℕ)} (h : MAD A) :
    ∃ E ⊆ A, E.Countable ∧ Katetov (generatedIdeal (A \ E)) densityZero := by
  obtain ⟨E,s,c,k⟩ := near_density h
  exact ⟨E,s,c,k.katetov⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory SetIdeal
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ SS A ∧ ¬ Katetov (generatedIdeal A) densityZero := by
  obtain ⟨A,m,b,k,_⟩ := Residual.density_mad_ch ch
  exact ⟨A,m,fun e => b (omegaBlockSS_of_ss e).block,k⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory SetIdeal

-- One and the same MAD, not a disjunction of two examples.
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D, MAD D ∧ (∀ a ∈ D, densityZero.Small a) ∧ OmegaBlockSS D ∧
      Tight D ∧ ¬ FinHurewicz (generatedIdeal D) ∧ ¬ SS D := by
  obtain ⟨D,hm,s,o,t,c,f⟩ := Dyadic.noncanjar_ch ch
  exact ⟨D,hm,s,o,t,fun h => c h.canjar,f⟩
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing SetIdeal MADTheory
open scoped Forcing

example (J : SetIdeal Conv.Point) (h : Katetov J Conv.ideal) :
    Katetov J Sacks.trace := h.trans Conv.toTrace

example {A : Set (Set ℕ)} (ha : MAD A) (h : Katetov (generatedIdeal A) Conv.ideal) :
    ∃ v : ℕ → Sacks.Algebra, InfiniteName v ∧
      (⨅ a : A, finiteOn v a.val) ≠ ⊥ := by
  by_contra! bad
  exact Conv.of_sacks ha bad h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example (C D : MADTheory.RowPartition.Part) (h : MADTheory.RowPartition.Arrow C D) :
    MADTheory.RowPartition.Light C D ∧ MADTheory.RowPartition.Light D C :=
  ⟨h.light,h.reverse_light⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
example (v : ℕ → Forcing.PartitionMAD.Algebra) :
    Forcing.infiniteValue v ≤ ⨆ a,
      Forcing.PartitionMAD.member a ⊓ Forcing.meetValue v a :=
  Forcing.PartitionMAD.maximal v

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example (p : Condition) (J : IdealTable) (h : Valid J p) (hc : CanjarAt J p) :
    ∃ q ≤ p, ∃ Y : Set ℕ, Y.Infinite ∧ Y ∈ MADTheory.Orthogonal p.family := by
  obtain ⟨q,hq,Y,_,pos,ho,_⟩ := (hc.pPositive h).thin h le_rfl h.proper
  exact ⟨q,hq,Y,h.infinite hq pos,ho⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example (p : Condition) (J : IdealTable) (h : Valid J p) (hc : CanjarAt J p)
    (X : ℕ → Set ℕ) (hx : ∀ i, Pos J p (X i)) :
    ¬ Pairwise (fun i j => Disjoint (X i) (X j)) := hc.no_rows h le_rfl hx

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example (p : Condition) (J : IdealTable) (h : Valid J p) (hc : CanjarAt J p) :
    ∃ q ≤ p, ∃ Y, Atom J q Y := by
  obtain ⟨q,hq,Y,_,_,a⟩ := hc.atom h le_rfl h.proper
  exact ⟨q,hq,Y,a⟩

open scoped Forcing
open Forcing.PartitionMAD
example : ∃ p : Condition, GenericMADBelow p ∧
    ∀ q ≤ p, ∀ J, Valid J q → ¬ HurewiczAt J q := by
  obtain ⟨p,hp,_⟩ := exists_seed
  exact ⟨p,generic_no_hurewicz hp⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example (J : IdealTable) (p : Condition) (h : Valid J p) (hc : CanjarAt J p) :
    ∃ q ≤ p, ∃ U : IdealTable, Forcing.PartitionMAD.FreeUltra U q ∧
      ∃ v : ℕ → Forcing.Completion (Fiber J p),
        (projects h).embed (Forcing.cone q) ≤ Forcing.infiniteValue v ∧
        ∀ b : Set ℕ, (projects h).embed (Forcing.cone q ⊓ U b) ≤ Forcing.finiteOn v bᶜ := by
  obtain ⟨q,qp,_,_,_,_,u,_,inf,sub⟩ := hc.diagonal h le_rfl h.proper
  exact ⟨q,qp,_,u,_,inf,sub⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example (p : Condition) (hp : p.family.Infinite) : ¬ WeakAt p univ :=
  not_weak hp (valid_small hp).proper

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing
open Forcing.PartitionMAD
example : ∃ p : Condition, GenericMADBelow p ∧
    inExtension (Forcing.cone p) ≤ ⨆ w : ℕ → CohenExtension, Forcing.infiniteValue w ⊓
      ⨅ b, (inExtension (small b))ᶜ ⊔ Forcing.finiteOn w b := by
  obtain ⟨p,hp,h⟩ := exists_seed
  exact ⟨p,h,cohen_destruction hp⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal Forcing Forcing.MadMathias
open scoped NNReal

example {u v : ℕ → ℝ≥0}
    (pu : (summableIdeal u).IsProper) (tu : Tall (summableIdeal u))
    (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v))
    (A : Set (Set ℕ)) :
    MadMiller.Destroys (generatedIdeal A) (⊤ : SeriesAlgebra u) ↔
      MadMiller.Destroys (generatedIdeal A) (⊤ : SeriesAlgebra v) :=
  series_mad_top pu tu pv tv _

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.Parametrized in
example (h : DiamondD) : DiamondB := diamondB_of_diamondD h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.Parametrized in
example (u : History) (g : Seq) : Window u g ∈ MADTheory.Orthogonal (range u) :=
  window_orthogonal g

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.Parametrized in
example {A : Set (Set ℕ)} {i : MADTheory.Parametrized.Index} (d : Listing A i) :
    Measurable (readCost d) := measurable_readCost d

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.Parametrized in
example {D : Set (Set ℕ)} (h : Prepared Often D) : AlmostStronglySeparable D :=
  h.often

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.Parametrized in
example (h : DiamondD) :
    ∃ D, MAD D ∧ #D = ℵ₁ ∧ SetIdeal.Raving (generatedIdeal D) ∧ SS D := raving_mad h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {J : SetIdeal ℕ} (h : SetIdeal.FiniteSquareLike J) : SetIdeal.DenseHit J :=
  h.denseHit

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing in
example {A : Set (Set ℕ)} (h : SetIdeal.FiniteSquareLike (generatedIdeal A))
    (I : Type) {v : ℕ → Completion (Cohen.Poset I)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  (Cohen.resistant_of_finiteSquareLike h I).family hv

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing in
example (W : Set (List Bool)) :
    Cohen.trace.Small W ↔ IsMeagre (Sacks.visits W) :=
  Cohen.trace_small

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing in
example {J : SetIdeal ℕ} (h : ¬ SetIdeal.DenseHit J) :
    ∃ v : ℕ → Completion (Cohen.Poset ℕ), InfiniteName v ∧
      ∀ a : Set ℕ, J.Small a → finiteOn v a = ⊤ := by
  obtain ⟨_,_,g,s⟩ := Cohen.labels_of_not_denseHit h
  exact Cohen.destroy_of_labels g s

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {A : Set (Set ℕ)} (h : MAD A) :
    MADTheory.CohenIndestructible A ↔ ¬ SetIdeal.Katetov (generatedIdeal A) Forcing.Cohen.trace :=
  Forcing.Cohen.indestructible_iff_no_trace h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example (y : Forcing.Sacks.Space) : Continuous (Forcing.Sacks.cube y) :=
  Forcing.Sacks.cube_continuous y

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {W : Set (List Bool)} (h : Forcing.Sacks.trace.Small W) :
    IsMeagre (⋂ m, closure (Forcing.Sacks.tailVisits W m)) :=
  Forcing.Sacks.trace_bad_small h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {g : Forcing.Sacks.Space → Forcing.Sacks.Space} (i : Function.Injective g) :
    SetIdeal.Positive Forcing.Sacks.trace (Forcing.Sacks.nodes g) :=
  Forcing.Sacks.nodes_positive i

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Forcing in
example (h : SetIdeal.covering Invariants.Cichon.category = 𝔠) :
    ∃ D, MAD D ∧ ∀ (v : ℕ → Forcing.Sacks.Algebra) (p : Forcing.Sacks.Algebra),
      p ≤ Forcing.infiniteValue v → (∀ a ∈ D, p ≤ Forcing.finiteOn v a) → p = ⊥ :=
  Forcing.Sacks.mad_of_cov_category h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open TBE.PsiSpace.Stars Invariants

example {A : Set (Set ℕ)} (ha : ADFamily A) :
    Strong .menger (TBE.PsiSpace A) ↔ #A < dominatingNumber :=
  strong_star_menger_iff ha

example {A : Set (Set ℕ)} (ha : ADFamily A) (h : supportCof A ≤ #A) :
    Ordinary .hurewicz (TBE.PsiSpace A) ↔ #A < boundingNumber :=
  ordinary_iff_of_support ha h

example (X : Type) [Infinite X] :
    Order.cof (ℕ → Finset X) = max dominatingNumber (Order.cof (PCF.FixedSets X ℵ₀)) :=
  table_cof X

example (h : boundingNumber = ℵ₁) (lt : ℵ₁ < dominatingNumber) :
    ∃ A, R0.AlmostDisjoint A ∧ #A = ℵ₁ ∧ Strong .menger (TBE.PsiSpace A) ∧
      ¬ Ordinary .hurewicz (TBE.PsiSpace A) :=
  strong_menger_not_star_hurewicz h lt

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open MADTheory.TailBlocks
example (hd : Invariants.dominatingNumber = ℵ₁) :
    ∃ S : Index → Set ℕ, Tail S := exists_tail hd
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal Forcing MADTheory.TailBlocks
example (hd : Invariants.dominatingNumber = ℵ₁) :
    ∃ S : Index → Set ℕ, Tail S ∧ ∀ J : SetIdeal ℕ, Admissible J → HurewiczCodes J →
      MadMathias.Tail.Preserves (MadMathias.smallFamily J) S := by
  obtain ⟨S,hS⟩ := exists_tail hd
  exact ⟨S,hS,fun _ a h => (MadMathias.Tail.ideal_preserves a h hS).2⟩
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing SetIdeal
example {B : Type} [CompleteBooleanAlgebra B] {p : B} {I J : SetIdeal ℕ}
    (ai : Admissible I) (aj : Admissible J) (hij : Katetov I J)
    (h : MadMiller.Destroys J p) : MadMiller.Destroys I p :=
  (IdealEscape.destroyed_iff ai).mp
    (((IdealEscape.destroyed_iff aj).mpr h).of_katetov hij)
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing MADTheory
example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ w : ℕ → Completion Hechler.Poset, InfiniteName w ∧
      (⨅ a : A, finiteOn w a.val) = ⊤ := by
  obtain ⟨w,h,m⟩ := IdealEscape.hechler ha.1
  exact ⟨w,infiniteValue_iff.mp (top_unique h),top_unique
    (le_iInf fun a : A => m _ (inIdeal_of_mem a.property))⟩
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing SetIdeal
example : ¬ WeakPIdeal MadLaver.trace :=
  fun h => h.not_finiteSquare MadLaver.square_below
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing IdealEscape
example {B : Type} [CompleteBooleanAlgebra B] {p : B}
    (d : Destroyed MadLaver.trace p) {A : Set (Set ℕ)} (ha : MAD A) :
    MadMiller.Destroys (generatedIdeal A) p := by
  obtain ⟨v,hv⟩ := square_iff.mp ((MadLaver.trace_iff_square p).1.mp d)
  exact hv.ad ha.1
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {I : SetIdeal ℕ} (hi : SetIdeal.Admissible I) (w : SetIdeal.WeakPIdeal I)
    (e : ℕ → Set ℕ) (h : ∀ i, I.Small (e i)) :
    ∃ y, SetIdeal.Positive I y ∧ ∀ i, (y ∩ e i).Finite :=
  w.escape_countable hi e h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example : R0.AlmostDisjoint (range MADTheory.TightGrid.cell) :=
  MADTheory.TightGrid.cells_ad

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D : Set (Set ℕ), MAD D ∧ SetIdeal.FiniteSquareLike (generatedIdeal D) ∧
      ¬ MADTheory.Tight D :=
  MADTheory.TightGrid.square_not_tight_ch ch

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal
example {J : SetIdeal ℕ} (h : J.FinRamsey) : J.PositiveTrees := h.positiveTrees

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal
example {J : SetIdeal ℕ} (hj : J.Admissible) (an : MeasureTheory.AnalyticSet J.codes)
    (h : J.PositiveTrees) : J.FinSelective :=
  (analytic_finSelective_iff hj an).mpr (h.countable_of_analytic an)

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open SetIdeal Invariants.Cichon
example {J : SetIdeal ℕ} (hj : J.Admissible) (an : MeasurableSet J.codes)
    (h : ¬ J.dual.IsCountablyGenerated) : covering category ≤ cofinality J :=
  borel_cov_le_cof hj an h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing.MadMathias

example {F : Filter ℕ} [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) (h : NoED (generators F)) :
    ∃ D : Set (Poset (generators F) univ), D.Countable ∧ ∀ p, ∃ q ∈ D, q ≤ p :=
  (borel_noED_iff_dense free b).mp h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing Forcing.MadMathias

example {F : Filter ℕ} [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) (h : NoED (generators F)) :
    Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ)) :=
  cohen_of_borel_noED free b h

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {A : Set (Set ℕ)} {P : Set MADTheory.PsiRepair.Pair}
    (h : MADTheory.PsiRepair.System A P) (C : Set ℕ) :
    ∃ B D, A ⊆ B ∧ C ⊆ D ∧ MADTheory.PsiRepair.System B (insert (C,D) P) :=
  h.extend C

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ B, A ⊆ B ∧ MAD B ∧ TBE.PsiSpace.AlmostNormal B ∧ ¬ NormalSpace (TBE.PsiSpace B) :=
  TBE.PsiSpace.almostNormal_extension_ch ch ha hc

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ TBE.PsiSpace.AlmostNormal A ∧ ¬ NormalSpace (TBE.PsiSpace A) :=
  TBE.PsiSpace.exists_almostNormal_mad_ch ch

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open TBE.PsiSpace MADTheory Forcing TopologicalSpace
example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠) :
    IsTopologicalBasis {s : Set (remainder A) | IsClopen s} :=
  (sacks_zero_dimensional ha (fun _ => Sacks.preserves_small ha small)).2

example {A : Set (Set ℕ)} (h : Tight A)
    (no : ∀ (B : Set A) (D : Set ℕ), Partitions B D → B.Finite ∨ (Bᶜ : Set A).Finite) :
    ∃ x : PsiBeta A, remainder A = {x} :=
  (sacks_one_point_iff h.weaklyTight.mad (fun _ => Sacks.preserves_mad h)).mpr no
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {A : Set (Set ℕ)} {Y : Type} (q : A → Y)
    (h : MADTheory.Grouping.Binary q) : IsClosedMap (MADTheory.Grouping.project q) :=
  MADTheory.Grouping.project_closed q h.finite
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open TBE TBE.PsiSpace MADTheory Invariants TopologicalSpace
example {A : Set (Set ℕ)} (h : MAD A) :
    ∃ B, MAD B ∧ BinaryImage A B ∧ IsTopologicalBasis {s : Set (remainder B) | IsClopen s} := by
  obtain ⟨B,hb,i,_,k,_⟩ := exists_binary_image h
  exact ⟨B,hb,i,k⟩

example {A : Set (Set ℕ)} (h : MAD A) (e : almostDisjointnessNumber = 𝔠) :
    ∃ B, Mrowka B ∧ ∀ s, InIdeal B s ↔ InIdeal A s := by
  obtain ⟨B,hb,k⟩ := exists_mrowka_image h e
  exact ⟨B,hb,k.1⟩
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {B : Type} [CompleteBooleanAlgebra B]
    (h : Forcing.OmegaBounding B) {p : B} (hp : p ≠ ⊥) :
    ¬ Forcing.IdealEscape.Destroyed Forcing.MadMiller.trace p :=
  Forcing.MadMiller.bounding_preserves_trace h hp
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {B : Type} [CompleteBooleanAlgebra B] {p : B} {J : SetIdeal ℕ}
    (adm : SetIdeal.Admissible J) (tall : SetIdeal.Tall J)
    (hd : Forcing.MadMiller.Destroys J p) :
    Forcing.IdealEscape.Destroyed Forcing.Sacks.trace p :=
  Forcing.Sacks.trace_of_tall adm tall ((Forcing.IdealEscape.destroyed_iff adm).mpr hd)
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
example {A : Set (Set ℕ)} {W : Set (List Bool)} (pos : SetIdeal.Positive Forcing.Sacks.trace W) :
    SetIdeal.KatetovBlass (generatedIdeal A) (Forcing.Sacks.trace.localize W) ↔
      SetIdeal.KatetovBlass (generatedIdeal A) Forcing.Sacks.trace :=
  Forcing.Sacks.uniform_kb_iff pos
end InfinitaryCombinatorics

namespace InfinitaryCombinatorics
open Set Cardinal
open Forcing Forcing.StemIteration
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ C : Presentation (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType (· ≠ ·),
      C.ContinuumValue ∧ MADValue C.Algebra ℵ₁ ∧ SharedValues C.Algebra (Order.succ ℵ₁) := by
  obtain ⟨_,_,_,_,C,joint⟩ := ed_aleph_two_mad ch
  exact ⟨C,joint.2.1,joint.1.2.2,joint.2.2.2.2.2.1⟩
end InfinitaryCombinatorics
