import InfinitaryCombinatorics

/-! 小理想、猜测序列与完全可分几乎不交族。 -/

open Set Cardinal InfinitaryCombinatorics

namespace InfinitaryCombinatorics.SetIdeal

open MADTheory Forcing.Random

-- Reuse the weights, properness and tallness from the random-real construction.
example : ¬ Katetov Harmonic.ideal Conv.ideal ∧ ¬ Katetov Conv.ideal Harmonic.ideal :=
  summable_incomparable_conv ((summable_proper Harmonic.mass).mp Harmonic.admissible.1)
    Harmonic.tall

-- Even a positive restriction of density zero admits a bijective reduction.
example {Q : Set ℕ} (hQ : Positive densityZero Q) :
    ∃ e : ℕ ≃ Conv.Point, KatetovMap Conv.ideal (densityZero.localize (· ∈ Q)) e :=
  (conv_strict_densityZero_local hQ).1

end InfinitaryCombinatorics.SetIdeal

-- At countable cofinality the simultaneous guessing sequence is almost disjoint.
example {τ : Cardinal.{u}} (ht : τ.IsRegular) (gap : ℵ₁ < τ) :
    ∃ p C, PartitionedClubGuessing (CofinalityPoints (PCF.Point τ) ℵ₀) ℵ₀ p C ∧
      (CofinalityPoints (PCF.Point τ) ℵ₀).Pairwise (fun a b => (C a ∩ C b).Finite) := by
  have hs := cofinalityPoints_stationary isRegular_aleph0 ht (aleph0_lt_aleph_one.trans gap)
  obtain ⟨p,C,h⟩ := shelah_partitioned_club_guessing isRegular_aleph0 ht
    (by rwa [succ_aleph0]) hs Subset.rfl
  exact ⟨p,C,h,fun _ ha _ hb ne => mk_set_lt_aleph0_iff.mp (h.intersections ha hb ne)⟩

namespace InfinitaryCombinatorics.SetIdeal

section
open scoped ENNReal
open PcfProject.Ideal

-- The basis here is for literal inclusion.
example (J : SetIdeal ℕ) (hf : Frechet J) :
    J.orthogonal.dual.IsCountablyGenerated ↔ ∃ r : ℕ → ℕ, J = finiteByRows r := by
  rw [countablyGenerated_orthogonal_iff_finiteByRows,(frechet_iff_double J).mp hf]

example {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ) (hl : LowerSC φ) (hf : Frechet h.exh) :
    ¬ FSigma h.exh ↔
      ∃ e : ℕ ≃ ℕ × ℕ, h.exh.pushforward e = product (emptyOnly ℕ) (finiteSet ℕ) :=
  h.frechet_exh_not_fsigma_iff_equiv_product hl hf

example (r : ℕ → ℕ) :
    PIdeal (finiteByRows r) ∧
      (PositivePseudointersections (finiteByRows r) ↔ (infiniteRowIndices r).Finite) :=
  ⟨finiteByRows_pIdeal r,finiteByRows_pPlus_iff⟩

end

section
open scoped NNReal

-- The same map of the quotient reflects the unrestricted relation and both finer ones.
example : ∃ e : RelEmbedding (α := ModFin) (β := SetIdeal ℕ) (· ≤ ·) Katetov,
    ∀ x y, (PcfProject.Ideal.Le (e x) (e y) ↔ x ≤ y) ∧
      (KatetovBlass (e x) (e y) ↔ x ≤ y) := by
  obtain ⟨e,_,reflects⟩ := summable_quotient_embedding
  exact ⟨e,reflects⟩

example : ∃ F : Set (SetIdeal ℕ), #F = 𝔠 ∧ IsAntichain Katetov F ∧
    ∀ J ∈ F, J.IsProper ∧ Tall J ∧ ∃ w : ℕ → ℝ≥0, J = summableIdeal w := by
  obtain ⟨F,size,anti,tall⟩ := MADTheory.summable_antichain_continuum
  refine ⟨F,size,anti,fun J hJ => ?_⟩
  obtain ⟨hp,ht,w,_,_,_,eq⟩ := tall J hJ
  exact ⟨hp,ht,w,eq⟩

-- The order comparison is exact in both directions at every pair of stages.
example : ∃ f : PCF.Point Invariants.boundingNumber → SetIdeal ℕ,
    (∀ i, (f i).IsProper ∧ Tall (f i)) ∧ ∀ i j, Katetov (f i) (f j) ↔ j ≤ i := by
  obtain ⟨S,A,h⟩ := MADTheory.summable_chains_boundingNumber
  exact ⟨fun i => summableIdeal (S.code (A i)ᶜ),
    fun _ => ⟨S.code_proper _,S.code_tall _⟩,fun i j => (h i j).2⟩

end

end InfinitaryCombinatorics.SetIdeal

section
open PCF SetIdeal Ordinal

-- The test club is chosen after the enumerations, even for τ = κ⁺.
example {κ : Cardinal.{u}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {S : Set (Point (Order.succ κ))} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point (Order.succ κ)) κ) :
    ∃ f : Point (Order.succ κ) → Point κ → Point (Order.succ κ),
      (∀ δ ∈ S, StrictMono (f δ) ∧ ClubBelow (range (f δ)) δ ∧
        typeLT (range (f δ)) = κ.ord) ∧
      ∀ E, IsClub E → Stationary {δ ∈ S | Stationary {i | f δ (Order.succ i) ∈ E}} := by
  obtain ⟨f,h⟩ := weak_club_guessing_succ hk hu hs hS
  exact ⟨f,fun δ hδ =>
    ⟨(h.rows δ hδ).strict,(h.rows δ hδ).club,(h.rows δ hδ).order_type⟩,h.guesses⟩

-- A normal guessing ideal whose quotient already has the maximum cardinality.
example {κ τ : Cardinal.{u}} (hk : κ.IsRegular) (hu : ℵ₀ < κ) (ht : τ.IsRegular)
    (lt : κ < τ) (hc : Order.cof (Point τ) ≠ ℵ₀) :
    ∃ f : Point τ → Point κ → Point τ,
      let J := successorGuessIdeal hc (CofinalityPoints (Point τ) κ) f
      J.IsProper ∧ SetIdeal.Normal J ∧ #(Filter.Germ (dual J) Prop) = 2 ^ τ := by
  obtain ⟨p,f,hp,guess,hits⟩ := shelah_partitioned_successor_guessing hk hu ht lt
    (cofinalityPoints_stationary hk ht lt) Subset.rfl
  have ck : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hk.cof_ord
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  refine ⟨f,(successorGuessIdeal.proper_iff hc guess.rows).mpr guess,
    successorGuessIdeal.normal hc guess.rows (hu.trans_eq ck.symm).ne' small,?_⟩
  simpa only [Point,mk_ord_toType] using (guess.partition_size hc hp hits).1

end

namespace InfinitaryCombinatorics.SetIdeal

open MADTheory

-- No exceptions among the rows. A change of complexity can take place
-- inside one Katětov–Blass degree even though the P-ideal property survives.
example (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ} (ha : Admissible J) (hf : FSigma J)
    (hp : PIdeal J) :
    PIdeal (rowPower e J) ∧ RudinBlass J (rowPower e J) ∧
    KatetovBlass (rowPower e J) J ∧ ¬ RudinKeisler (rowPower e J) J ∧
    ¬ ∃ H : ℕ → ℕ → Set (ℕ → Bool), (∀ i n, IsOpen (H i n)) ∧
      codes (rowPower e J) = ⋃ i, ⋂ n, H i n :=
  ⟨rowPower_pIdeal e hp,rowPower_rb e ha,rowPower_kb e J,
   rowPower_not_rk e ha hf,rowPower_not_gdelta_sigma e hf ha⟩

-- Despite the lack of positive pseudointersections, each member is
-- incomparable with the convergence ideal, in both directions.
example : ∃ G : Set (SetIdeal ℕ), #G = 𝔠 ∧ IsAntichain Katetov G ∧
    ∀ J ∈ G, Tall J ∧ PIdeal J ∧ ¬ PositivePseudointersections J ∧
      ¬ Katetov J Conv.ideal ∧ ¬ Katetov Conv.ideal J := by
  obtain ⟨G,size,anti,spec⟩ := rowPower_antichain_continuum Nat.pairEquiv.symm
  refine ⟨G,size,anti,fun J hJ => ?_⟩
  obtain ⟨ha,ht,hp,_,hw,no,_⟩ := spec J hJ
  exact ⟨ht,hp,no,hp.not_katetov_conv ha ht,(hw.cantorFinBW ha.1).not_conv ha⟩

-- On the Fréchet side a Gδσ presentation is enough for P⁺.
open scoped ENNReal in
example {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ) (hl : LowerSC φ) (hf : Frechet h.exh) :
    PositivePseudointersections h.exh ↔
      ∃ H : ℕ → ℕ → Set (ℕ → Bool), (∀ i n, IsOpen (H i n)) ∧
        codes h.exh = ⋃ i, ⋂ n, H i n :=
  (h.exh_pPlus_iff_fsigma hl).trans (h.frechet_exh_fsigma_iff_gdelta_sigma hl hf)

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics.MADTheory

open SetIdeal

-- A map between two generated ideals can be tested on the base and the generators.
example {J K : SetIdeal ℕ} {A B : Set (Set ℕ)} {f : ℕ → ℕ} (h : MaximalMod J A)
    (base : KatetovMap K J f) (test : ∀ b ∈ B, (supportMod J A (f ⁻¹' b)).Finite) :
    KatetovMap (generatedMod K B) (generatedMod J A) f := by
  apply h.katetovMap_between_generatedMod_iff.mpr
  exact ⟨fun s hs => (h.generatedMod_small_iff _).mp (le_generatedMod J A _ (base s hs)),test⟩

example {J : SetIdeal ℕ} (hf : FSigma J) (hj : Admissible J) :
    ∃ A : Set (Set ℕ), MaximalMod J A ∧ #A = 𝔠 :=
  exists_continuum_maximalMod_of_fsigma hf hj

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open Invariants PCF

-- The countable covering formula suffices on its own once ℵ₁ < 𝔟.
example (h : CountableCoverFormula.{0}) (b : ℵ₁ < boundingNumber)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_countable_formula h b hb hc

example (h : ShelahStrong.{0}) (b : ℵ₁ < boundingNumber) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  family_of_ssh h b

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics

open PCF Ordinal

-- One binary coloring, chosen before the target club.
example {ν τ : Cardinal} (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (lt : Order.succ ν < τ) {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → Fin 2),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ∀ i, Stationary {j | f δ (Order.succ j) ∈ E ∧ c j = i}} :=
  shelah_finite_successor_colors hν ht lt 2 (by decide) hs hS

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.MADTheory

section
open SetIdeal Invariants

-- Under CH the base ideal need not be a P-ideal.
example {J : SetIdeal ℕ} (hj : Admissible J) (hf : FSigma J)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, CompletelySeparableMod J A ∧
      ∀ X, Positive (generatedMod J A) X → #{a ∈ A | a ⊆ X} = 𝔠 := by
  obtain ⟨A,cs,_⟩ := completelySeparableMod_of_ch hf hj ch
  exact ⟨A,cs,fun _ hx => cs.many hj hx⟩

-- For admissible P-ideals the two sides of the dichotomy have different sizes.
example {J : SetIdeal ℕ} (hj : Admissible J) (hp : PIdeal J) :
    (∃ A : Set (Set ℕ), A.Countable ∧ A.Infinite ∧ A.Pairwise Disjoint ∧ MaximalMod J A) ∨
      ∀ A : Set (Set ℕ), MaximalMod J A → A.Infinite → boundingNumber ≤ #A := by
  by_cases h : PositivePseudointersections J
  · exact Or.inr fun _ ha hi => ha.boundingNumber_le hi hj hp h
  exact Or.inl ((not_pPlus_iff_countable_disjoint_maximalMod hj hp).mp h)

-- Preserve a single Katětov witness after thinning the generator family.
example {J K : SetIdeal ℕ} {A : Set (Set ℕ)} {f : ℕ → ℕ} (ha : ADMod J A)
    (hp : PIdeal K) (hf : KatetovMap K (generatedMod J A) f) :
    ∃ F : Set (Set ℕ), F.Countable ∧ F ⊆ A ∧ KatetovMap K (generatedMod J F) f :=
  (ha.katetovMap_countable_iff hp).mp hf

-- A single subset of Z works for all parameters. Only the traces on Z must be small.
example {P : Type} [TopologicalSpace P] [PolishSpace P]
    {J : SetIdeal ℕ} (hf : FSigma J) (hj : Admissible J)
    {A : Set (Set ℕ)} (ha : ADMod J A) {Z : Set ℕ} (hz : Positive (generatedMod J A) Z)
    (few : #(supportMod J A Z) < compactPartitionNumber)
    {d : P → ℕ → Bool} (hd : Continuous d)
    (hs : ∀ p, (generatedMod J A).Small (· ∈ ({n | d p n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive J Y ∧ ∀ p, J.Small (· ∈ (Y ∩ {n | d p n = true} : Set ℕ)) := by
  obtain ⟨Y,sub,pos,hit,_⟩ := ha.avoid_polish hj hf hz few hd hs
  exact ⟨Y,sub,pos,hit⟩

example {J K : SetIdeal ℕ} {f : ℕ → ℕ} {A : Set (Set ℕ)}
    (ha : ADMod J A) (hf : FSigma J) (hk : MeasureTheory.AnalyticSet K.codes)
    (few : #A < compactPartitionNumber) (map : KatetovMap K (generatedMod J A) f) :
    ∃ F : Set (Set ℕ), F.Countable ∧ F ⊆ A ∧ KatetovMap K (generatedMod J F) f :=
  (ha.katetovMap_analytic_countable_iff hf hk few).mp map

end

section
open SetIdeal Invariants TopologicalSpace

example {J : SetIdeal ℕ} {A : Set (Set ℕ)} (ha : ADMod J A)
    (hj : Admissible J) (hp : PositivePseudointersections J) :
    PositivePseudointersections (generatedMod J A) :=
  ha.generatedMod_pPlus hj hp

-- The parameters may have many outputs. The same Y works for all of them.
example {P : Type} [TopologicalSpace P] [MetrizableSpace P] [SecondCountableTopology P]
    {J : SetIdeal ℕ} (hf : FSigma J) (hj : Admissible J) (hp : ∀ D : Set P, IsClosed D → BaireSpace D)
    {A : Set (Set ℕ)} (ha : ADMod J A) {Z : Set ℕ} (hz : Positive (generatedMod J A) Z)
    (small : #(supportMod J A Z) < dominatingNumber)
    {R : Set (P × (ℕ → Bool))} (hr : IsClosed R)
    (hs : ∀ r ∈ R, (generatedMod J A).Small (· ∈ ({n | r.2 n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p d, (p,d) ∈ R → J.Small (· ∈ (Y ∩ {n | d n = true} : Set ℕ)) :=
  ha.avoid_closed_relation hj hf (.of_closed_baire hp) hz small hr hs

end

open SetIdeal TopologicalSpace in
-- The intersection bound can depend on the output. The domain Y is fixed.
example {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    {A : Set (Set ℕ)} (ha : ADFamily A) {C : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    {Z : Set ℕ} (hz : Positive (generatedMod (blockWidth C) A) Z)
    {d : X → ℕ → Bool} (hd : Continuous d)
    (hs : ∀ p, (generatedMod (blockWidth C) A).Small
      (· ∈ ({i | d p i = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod (blockWidth C) A) Y ∧
      ∀ p, ∃ k : ℕ, ∀ n, (Y ∩ {i | d p i = true} ∩ C n).encard ≤ k := by
  have hl (i : ℕ) : {n | i ∈ C n}.Finite := Set.Subsingleton.finite (by
    intro m hm n hn
    exact Classical.byContradiction fun ne => disjoint_left.mp (disj ne) hm hn)
  exact avoid_block_width (D := fun p => {i | d p i = true}) ha hc hl hb hz
    (fun n => (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply n).comp hd)) hs

section
open SetIdeal

-- W is closed relative to the family of codes.
example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ W : Set (adCodes A), IsClosed W ∧ Nonempty (W ≃ₜ ℚ) :=
  closed_rat_adCodes ha

example {A : Set (Set ℕ)} {C : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hj : (blockWidth C).IsProper)
    (hi : A.Infinite) (ha : MaximalMod (blockWidth C) A) :
    ∃ W : Set (adCodes A), IsClosed W ∧ Nonempty (W ≃ₜ ℚ) :=
  ha.closed_rat_adCodes hi (blockWidth_presentation hc hl) (blockWidth_admissible hj)

end

section
open SetIdeal MeasureTheory

-- Analytic sources have the same Katětov comparisons with these two ideals.
-- The extension itself cannot reduce to the base.
example :
    ∃ A : Set (Set ℕ), #A = 𝔠 ∧ MaximalMod dyadicWidth A ∧
      ¬ Katetov (generatedMod dyadicWidth A) dyadicWidth ∧
      ∀ I : SetIdeal ℕ, AnalyticSet I.codes →
        (Katetov I (generatedMod dyadicWidth A) ↔ Katetov I dyadicWidth) := by
  obtain ⟨A,size,ma,_,_,_,_,_,strict,spec⟩ := dyadic_strict_extension
  exact ⟨A,size,ma,strict,fun I an => (spec I an).1⟩

example {A : Set (Set ℕ)} (ha : ADFamily A) {Z : Set ℕ} (hz : ¬ InIdeal A Z)
    {K : SetIdeal ℕ} (hk : Admissible K) (an : AnalyticSet K.codes) (tall : Tall K) :
    ¬ Katetov K ((generatedIdeal A).localize (· ∈ Z)) :=
  fun m => (analytic_predecessors_of_ad ha hz hk an).1.mp m tall

end

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.PCF
universe u

-- For each bounded part of a countable spectrum only local nonstationarity is needed.
example {I : Type u} {a : I → Cardinal.{u}} {κ : Cardinal.{u}}
    (hs : ∀ L ≤ κ, L.IsSingular → L.ord.cof = ℵ₁ → (highCountablePp L).Countable)
    (hi : #I ≤ ℵ₀) (hr : ∀ i, (a i).IsRegular) (hl : ∀ i, ℵ₁ < a i) :
    {τ | Possible a τ ∧ τ ≤ κ}.Countable :=
  (quietThrough_of_countable hs).spectrum hi hr hl

-- The same set of rows works for all columns and all possible cofinalities.
example {X Y : Type u} [Finite Y] {a : X × Y → Cardinal.{u}} {κ : Cardinal.{u}}
    (h : QuietThrough κ) (many : ¬ (Set.univ : Set X).Countable)
    (hr : ∀ i, (a i).IsRegular) (hl : ∀ i, ℵ₁ < a i) (hb : ∀ i, a i ≤ κ) :
    ∃ S : Set X, S.Countable ∧ S.Infinite ∧ ∀ τ, OnSupport a (S ×ˢ Set.univ) τ → τ ≤ κ :=
  h.countable_rows many hr hl hb

end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics.PCF
universe u
example {κ ρ : Cardinal.{u}} (h : QuietThrough κ) (lo : ℵ₁ ≤ ρ) (hi : ρ ≤ κ) :
    ShelahGuessing.H ℵ₁ ρ := h.meeting lo hi

example {ρ : Cardinal.{u}} (lo : ℵ₁ ≤ ρ) (fail : ¬ ShelahGuessing.H ℵ₁ ρ) :
    ∃ L ≤ ρ, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) :=
  stationary_high_of_not_meeting lo fail
end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open PCF Invariants

example {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (b : ℵ₁ < boundingNumber)
    (quiet : ∀ L < R0.splittingNumber, L.IsSingular → L.ord.cof = ℵ₁ →
      ¬ IsStationary (highCountablePp L)) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_nonstationary_pp quiet b hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics.MADTheory

open SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ Φ : (ℕ → Bool) → ℕ → Bool, Continuous Φ ∧ Function.Injective Φ ∧
      ∀ b : ℕ → Bool, (Φ b ∈ adCodes A ↔ {k | b k = true}.Finite) ∧
        (InIdeal A {i | Φ b i = true} ↔ {k | b k = true}.Finite) :=
  cantor_test_of_mad ha

-- A single code works for all extensions E of the original family.
example {J : SetIdeal ℕ} {A H E : Set (Set ℕ)} {Z : Set ℕ}
    {V : ℕ → Set ℕ} {Φ : (ℕ → Bool) → ℕ → Bool} (code : TraceCode J A Z H V Φ)
    (hs : ∀ s ∈ H, (generatedMod J A).Small (· ∈ (s ∩ Z : Set ℕ)))
    (sub : A ⊆ E) (he : ADMod J E) (b : ℕ → Bool) :
    (generatedMod J E).Small (· ∈ ({i | Φ b i = true} ∩ Z : Set ℕ)) ↔
      {k | b k = true}.Finite :=
  code.small_iff_finite hs sub he b

example {ι : Type} {K : ι → SetIdeal ℕ} {J : SetIdeal ℕ} {T : Set ℕ} {θ : Cardinal.{0}}
    {p : ℕ → ℕ} (hj : Admissible J) (orth : OrthogonalIdeals K)
    (hk : ∀ i, PIdeal (K i)) (hp : FiniteToOne p) :
    PositiveSelection (fun i => (K i).restrictAlong p) J T θ ↔
      ¬ TraceObstruction K ((J.localize (· ∈ T)).pushforward p) (p '' T) θ :=
  positiveSelection_restrictAlong_iff hj orth hk hp

example : TraceActive (chainPIdeal Triangular.A) (blockWidth Triangular.C) Set.univ ∧
    ¬ HasTraceMaximum (chainPIdeal Triangular.A) (blockWidth Triangular.C) Set.univ :=
  ⟨Triangular.active,Triangular.no_maximum⟩

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.BlockRows

open SetIdeal Cardinal

example {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y : Set ℕ}
    (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ E ⊆ S, E.Infinite →
      Positive (generatedMod (blockWidth C) A) (domain C Y E) := by
  obtain ⟨S,_,inf,res⟩ := residual_rows ha size hc dis (domain_univ_positive pos)
  exact ⟨S,inf,fun _ sub hi => res.positive sub hi hc⟩

end InfinitaryCombinatorics.MADTheory.BlockRows

namespace InfinitaryCombinatorics.MADTheory

open SetIdeal Cardinal

example {ι : Type} {K : ι → SetIdeal ℕ} {θ : Cardinal.{0}}
    (orth : OrthogonalIdeals K) (hk : ∀ i, PIdeal (K i))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (none : NoWidthObstruction K θ)
    {p : ℕ → ℕ} (hp : FiniteToOne p) {C : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    {T : Set ℕ} {A : Set (Set ℕ)} (ha : ADFamily A) (small : #{a ∈ A | Positive (blockWidth C) (a ∩ T)} ≤ θ)
    (assigned : ∀ a ∈ A, Positive (blockWidth C) (a ∩ T) → p '' (a ∩ T) ∈ componentSets K)
    (pos : Positive (generatedMod (blockWidth C) A) T) :
    ∃ Z ⊆ T, Positive (generatedMod (blockWidth C) A) Z ∧ p '' Z ∈ componentSets K :=
  (none.universal orth hk size split).width hp hc dis ha small assigned pos

example {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y : Set ℕ}
    (ha : ADFamily A) (size : #A < almostDisjointnessNumber) (split : #A < R0.splittingNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y) :
    let L := (generatedMod (blockWidth C) A).localize (· ∈ Y)
    KatetovBlass L Triangular.W ∧ ¬ Katetov Triangular.W L := by
  obtain ⟨embed,strict⟩ := strict_triangle_width ha size split hc dis pos
  exact ⟨embed.kb,strict⟩

example {ι : Type} {A : ι → ℕ → Set ℕ} {θ : Cardinal.{0}}
    (dec : ∀ i, Antitone (A i))
    (orth : OrthogonalIdeals (fun i => chainPIdeal (A i)))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (test : ∀ u : ℕ → ℕ, Triangular.support.InjOn u →
      ∃ i, ∀ n, Positive Triangular.W (u ⁻¹' A i n)) :
    UniversalSelection (fun i => chainPIdeal (A i)) θ :=
  (noWidthObstruction_of_triangle dec orth size split test).universal
    orth (fun i => chainPIdeal_pIdeal _) size split

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics

open PCF Invariants

-- ω₁-long rows at ω₂. The coloring does not depend on the club.
example (bound : min dominatingNumber (SetIdeal.uniformity Cichon.category) ≤ ℵ₁)
    {S : Set (Point (Order.succ (ℵ₁ : Cardinal.{0})))} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point (Order.succ ℵ₁)) ℵ₁) :
    ∃ (f : Point (Order.succ ℵ₁) → Point ℵ₁ → Point (Order.succ ℵ₁)) (c : Point ℵ₁ → ℕ),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have h : QuietThrough (ℵ₀ : Cardinal.{0}) := by
    intro L le _ cf _
    exact aleph0_lt_aleph_one.not_ge (cf.symm.trans_le ((Ordinal.cof_le_card L.ord).trans
      ((card_ord L).le.trans le)))
  have step := h.countable_colors le_rfl (isRegular_succ aleph0_lt_aleph_one.le)
  rw [succ_aleph0] at step
  exact step (Order.lt_succ _) (by simpa using bound) ℕ hs hS

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.MADTheory

open SetIdeal Invariants Cardinal in
-- Choose the tests before the Fσ base, generators, map and positive domain.
example {D : ℕ → Set ℕ} (dec : Antitone D)
    (gap : ∀ n, ∃ m > n, (D n \ D m).Infinite) :
    ∃ C : Set (Set ℕ), #C = boundingNumber ∧
      ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)) (p : ℕ → ℕ) (Y : Set ℕ),
        Admissible J → FSigma J → ADMod J A → FiniteToOne p →
        ((∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧
          FreeUltra.shadow (p '' Z) ⊆ FreeUltra.chainLocus D) ↔
          ∃ c ∈ C, Positive (generatedMod J A) (Y ∩ p ⁻¹' c)) := by
  obtain ⟨C,test,size⟩ := (universal_detection_minimum dec gap).2
  refine ⟨C,size,?_⟩
  simp only [FreeUltra.shadow_subset_chainLocus]
  exact test.2

open SetIdeal FreeUltra Invariants in
-- Selection survives for every size bound although the union fails countable compactness.
example (hb : boundingNumber = ℵ₁) :
    ∃ A : ℕ ⊕ boundingNumber.ord.ToType → ℕ → Set ℕ,
      (∀ θ, UniversalSelection (fun i => chainPIdeal (A i)) θ) ∧
      Dense (⋃ i, chainLocus (A i)) ∧ ¬ IsCountablyCompact (⋃ i, chainLocus (A i)) := by
  obtain ⟨A,_,_,dense,_,fail,_,sel,_⟩ := selecting_noncover hb
  exact ⟨A,sel.universal,dense,fail⟩

open SetIdeal Topology in
-- The point is prescribed. No countable compactness is needed for this direction.
example {X : Type*} [TopologicalSpace X] {A : Set (Set ℕ)} {C : ℕ → Set ℕ}
    {u : ℕ → X} {x : X} {Y : Set ℕ}
    (h : Bisequential X ∨ CountableFiniteNetSelection X)
    (ha : ADMod (blockWidth C) A)
    (visits : ∀ V ∈ 𝓝 x, Positive (generatedMod (blockWidth C) A) (Y ∩ u ⁻¹' V)) :
    ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧
      ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) :=
  (ha.width_converges_iff (h.imp_left Bisequential.countableUltraApprox)).mpr visits

open SetIdeal FreeUltra in
-- The pieces may overlap and the map is arbitrary.
example {ι : Type*} {D : ι → Set FreeUltra} {A : Set (Set ℕ)}
    {C : ℕ → Set ℕ} {Y : Set ℕ} (p : ℕ → ℕ)
    (hd : Dense (⋃ i, D i)) (hc : IsCountablyCompact (⋃ i, D i))
    (cl : ∀ i, IsClosed (D i)) (gd : ∀ i, IsGδ (D i))
    (ha : ADMod (blockWidth C) A) (hy : Positive (generatedMod (blockWidth C) A) Y) :
    (∃ b, Positive (generatedMod (blockWidth C) A) (Y ∩ p ⁻¹' {b})) ∨
    ∃ i, ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧
      ∀ q : FreeUltra, p '' Z ∈ q.val → q ∈ D i := by
  exact ha.fiber_or_closed_gdelta hd hc cl gd p hy

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.PCF

-- A single list, and the successful table is indexed strictly before the request.
example {ν : Cardinal} (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
    (h : QuietThrough ν) (ap : ApproachabilitySmall {γ : Point ν | Order.cof (Iio γ) = ℵ₁}) :
    TimedG ν :=
  TimedG.of_approachabilitySmall reg lim high (fun L lt => h L lt.le) ap

end InfinitaryCombinatorics.PCF

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open PCF Invariants

-- Only the double successors of singulars of countable cofinality are tested.
example (tables : ∀ ρ : Cardinal.{0}, ρ.IsSingular → ρ.ord.cof = ℵ₀ →
      EarlyCofinalTables (Order.succ (Order.succ ρ)))
    (b : ℵ₁ < boundingNumber) {B : Set (Set ℕ)}
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_countable_formula (countable_formula_iff_double_successors.mpr tables) b hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics

open PCF

-- The original guessing ideal retains a full-size Boolean quotient from a positive subdomain.
example {τ : Cardinal} {K I : Type} [LinearOrder K] [SuccOrder K] [WellFoundedLT K]
    {hc : Order.cof (Point τ) ≠ ℵ₀} {S T : Set (Point τ)}
    {p : Point τ → Set (Point τ)} {f : Point τ → K → Point τ} {c : K → I}
    (hp : FixedColorPartition hc S T p f c) :
    #(Filter.Germ (coloredGuessIdeal hc S f c).dual Prop) = 2 ^ τ := by
  simpa [Point] using hp.positive.quotient_card

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.MADTheory

open SetIdeal in
-- Keep the given map and positivity modulo the full family, regardless of its size.
example {J K : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ} (f : ℕ → ℕ)
    (ha : ADMod J A) (hj : Admissible J) (hf : FSigma J)
    (pos : Positive (generatedMod J A) Z) (cal : ModFinCalibre K ℵ₁)
    (map : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) f) :
    ∃ U ⊆ Z, Positive (generatedMod J A) U ∧ KatetovMap K (J.localize (· ∈ U)) f :=
  ha.localize_calibre_map hj hf.positivePseudointersections pos cal map

open Invariants in
-- Choose the lengths before choosing the factors and the finite arrays.
example (gap : boundingNumber < R0.splittingNumber.ord.cof) :
    sigma = R0.splittingNumber ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) →
        ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
          SmallProductsFiniteRows FirstCountableCountablyCompactT2 R0.splittingNumber h l :=
  sigma_eq_splittingNumber_iff_products.trans (small_products_seqCompact_iff_finite gap)

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open PCF Invariants

-- No covering computation is needed at or above the splitting number.
example (bounds : ∀ ρ : Cardinal.{0}, ρ.IsSingular → ρ.ord.cof = ℵ₀ →
      Order.succ ρ < R0.splittingNumber → countableCof ρ = Order.succ ρ)
    (b : ℵ₁ < boundingNumber) {B : Set (Set ℕ)}
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_local_covers (fun ρ hs cf lt =>
    (bounds ρ hs cf lt).trans_le (le_max_right _ _)) b hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal Cardinal Invariants in
/-- Choose the family before the ideal and before the positive trace. -/
example (pc : pseudoIntersectionNumber = 𝔠) {B : Set (Set ℕ)}
    (hb : R0.AlmostDisjoint B) (size : #B < 𝔠) :
    ∃ A, B ⊆ A ∧ StronglyTight (generatedIdeal A) ∧ SS A ∧
      ∀ J : SetIdeal ℕ, Admissible J → FSigma J →
        MaximalMod J {a ∈ A | Positive J a} ∧
        ∀ X, (supportMod J A X).Infinite → #{a ∈ A | Positive J a ∧ a ⊆ X} = 𝔠 := by
  obtain ⟨A,sub,h,_,_,_,_,st,ss,_⟩ := simultaneous_fsigma_strong pc hb size
  exact ⟨A,sub,st,ss,fun _ hj hf => ⟨h.maximal hj hf,fun _ => h.many hj hf⟩⟩

-- Choose the cone before testing any enlargement, including the original family.
example {T : Set (Set ℕ)} (split : R0.Splitting T)
    (baire : ∀ D : Set ℕ, D.Infinite →
      ∀ F : Set (adCodes {s ∈ T | D ⊆ s}), IsClosed F → BaireSpace F) :
    ∃ D : Set ℕ, D.Infinite ∧ #{s ∈ T | D ⊆ s} = 𝔠 := by
  obtain ⟨D,inf,large⟩ := full_trace_cone_of_closed_baire split
  exact ⟨D,inf,large T Subset.rfl (baire D inf)⟩

open Set Cardinal Invariants in
/-- The same path gives a missing trace and a selector positive on every
large set. The original family is allowed to be nonmaximal. -/
example {C : FinSequence ℕ} {A : Set (Set ℕ)} {I : Set ℕ} (ha : ADFamily A)
    (inf : I.Infinite) (split : ∀ Z ⊆ I, Z.Infinite → ∃ b ∈ A, R0.Splits (R0.trace C b) Z)
    (size : #A < dominatingNumber) :
    ∃ (P : MarkedSelectorData C A I (fun _ => false)) (p : FreeUltra),
      P.D ∈ p.val ∧ ∀ H : Set (Set ℕ), #H < 𝔠 → ∃ Q : SelectorCopies P p A H,
        ∀ i, ∀ x ∉ FiniteOnes, P.indices (Q.path i x) ∉ (fun b => I ∩ R0.trace C b) '' A ∧
          ∀ V ∈ p.val, ¬ InIdeal A
            ((fun n : P.D => (P.selected (Q.path i x) n).val) '' {n | n.val ∈ V}) := by
  obtain ⟨P,p,large,copies⟩ := selector_copies_of_relative_splitting ha Subset.rfl
    (fun _ => false) inf split ((mk_le_mk_of_subset (sep_subset _ _)).trans_lt size)
    (fun _ _ => (mk_le_mk_of_subset (sep_subset _ _)).trans_lt
      (size.trans_le dominating_le_continuum))
  refine ⟨P,p,large,fun H few => ?_⟩
  obtain ⟨Q⟩ := copies H few
  exact ⟨Q,fun i x hx => ⟨fun h => hx ((Q.old_trace_iff i x).mp h),Q.selected_positive i x hx⟩⟩

open Cardinal Invariants in
-- The bound can be checked on the active family after choosing the ultrafilter.
example {C : FinSequence ℕ} {U A H : Set (Set ℕ)} {I : Set ℕ}
    (P : MarkedSelectorData C U I (fun _ => false)) (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : P.D ∈ p.val)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < boundingNumber) (few : #H < 𝔠) :
    Nonempty (SelectorCopies P p A H) :=
  P.copies_fixed_of_few_active inc ha p large (small.trans_le boundingNumber_le_covDfin) few

open Set SetIdeal Cardinal Invariants in
-- Even after positive restrictions the colors can be chosen simultaneously.
example {I : Type} (J : I → SetIdeal ℕ) (X : I → Set ℕ)
    (size : #I < min dominatingNumber reapingNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (pos : ∀ i, Positive (J i) (X i)) :
    ∃ c : ℕ → ℕ, ∀ i n, Positive (J i) (c ⁻¹' {n} ∩ X i) :=
  common_partition_of_fsigma (fun i => (J i).localize (· ∈ X i))
    (lt_min_iff.mp size).1 (lt_min_iff.mp size).2
    (fun i => (ad i).localize_positive (pos i)) (fun i => (fs i).localize (X i))

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics

open Set Cardinal PCF Invariants

/-- Countably many colors at the very next cardinal, with no
local meeting or covering assumption. -/
example {ν : Cardinal.{0}} (hn : ℵ₀ ≤ ν)
    (bound : min dominatingNumber (SetIdeal.uniformity Cichon.category) ≤ Order.succ ν)
    {S : Set (Point (Order.succ (Order.succ ν)))} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point (Order.succ (Order.succ ν))) (Order.succ ν)) :
    ∃ (f : Point (Order.succ (Order.succ ν)) → Point (Order.succ ν) →
        Point (Order.succ (Order.succ ν))) (c : Point (Order.succ ν) → ℕ),
      GuessesSuccessors S f ∧
      ∀ E, IsClub E → Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have hν := hn.trans (Order.le_succ ν)
  obtain ⟨f,c,guess,_,_,hit⟩ := shelah_small_palette_guessing hn (isRegular_succ hν)
    (Order.lt_succ _) ℕ (Or.inl ⟨inferInstance,by simpa only [Cardinal.lift_id] using bound.trans_lt (Order.lt_succ _)⟩) hs hS
  exact ⟨f,c,guess,hit⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.MADTheory

open Set Filter SetIdeal in
/-- The repetitions have the same Katětov degree. One direction of the
comparison is lost when maps are required to have finite fibers. -/
example {h l : ℕ → ℕ} (pos : ∀ n, 0 < h n) (lim : Tendsto h atTop atTop)
    (growth : ∀ n, (n+1)^2 * h n ≤ l n) :
    ∃ J : SetIdeal ℕ, Admissible J ∧ Tall J ∧ FSigma J ∧
      Katetov (weightedWidth (rowBlocks l) h) J ∧
      KatetovBlass J (weightedWidth (rowBlocks l) h) ∧
      ¬ KatetovBlass (weightedWidth (rowBlocks l) h) J := by
  have hp := positive_row_lengths pos growth
  have live (n) : 0 < (rowBlocks l n).ncard := by rw [rowBlocks_ncard]; exact hp n
  have ok := (weighted_rowBlocks_ideal pos growth).1.1
  obtain ⟨ad,tall,fs⟩ := weightedWidth.copy_ideal (rowBlocks_finite l) pos live ok
  exact ⟨_,ad,tall,fs,weightedWidth.copy_separation (rowBlocks_finite l)
    (rowBlocks_disjoint hp) pos live ok lim⟩

open Set SetIdeal SetIdeal.weightedWidth.Spectrum in
-- Arbitrarily many almost disjoint generators may be added to a spectrum code.
example {s : Set ℕ} {A : Set (Set ℕ)} (ha : ADMod (ideal s) A)
    {Y : Set ℕ} (hy : Positive (generatedMod (ideal s) A) Y) :
    PositivePseudointersections (generatedMod (ideal s) A) ∧
      ¬ PIdeal ((generatedMod (ideal s) A).localize (· ∈ Y)) :=
  ⟨ha.weighted_pPlus (pos s) (properties s).1.1,
    ha.weighted_not_pIdeal fin dis (pos s) hy⟩

open Set SetIdeal Cardinal Invariants in
example (gap : boundingNumber < sigma.ord.cof) :
    ∃ J : SetIdeal ℕ, Admissible J ∧ Tall J ∧ FSigma J ∧
      SmallProductsPositiveLimits FirstCountableCountablyCompactT2 sigma J univ :=
  (small_products_seqCompact_iff_tall_fsigma gap).mp
    (smallProductsSeqCompact_iff_le_sigma.mpr le_rfl)

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open scoped Ordinal

example (s : R0.splittingNumber ≤ Order.succ (ℵ_ ω))
    (sq : WeakSquare (ℵ_ (ω : Ordinal.{0})))
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_first_limit_lists s (.of_weakSquare sq) hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal Cardinal Invariants Filter in
/-- For a single prescribed filter, a list shorter than the cofinality of
that particular ultrapower can always be handled inside the positive set. -/
example {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ} (ha : ADMod J A)
    (hj : Admissible J) (fs : FSigma J) (pos : Positive (generatedMod J A) Y)
    (p : FreeUltra) {I : Type} (f : I → ℕ → ℕ)
    (size : #I < Order.cof (Germ (p.val : Filter ℕ) ℕ)) :
    IntervalSolution (generatedMod J A) Y (fun _ => p) f := by
  by_contra fail
  exact size.not_ge ((ha.cof_germ_isLeast_interval_failure hj fs pos p).2 ⟨I,f,rfl,fail⟩)

open Set in
-- Both answers hold on exactly the set of indices supplied to the fixed product.
example {K : Type} [TopologicalSpace K] [FirstCountableTopology K] [T2Space K]
    {V : K → Type} [∀ y, TopologicalSpace (V y)] [∀ y, T2Space (V y)]
    (u : ℕ → K) (v : ∀ y, ℕ → V y) {S : Set ℕ} (inf : S.Infinite)
    (conv : ∃ p, S ∈ convergenceClass ((ReportFamily.forSequence u).joint v) p) :
    ∃ y, S ∈ convergenceClass u y ∧ ∃ t, S ∈ convergenceClass (v y) t := by
  obtain ⟨p,lim⟩ := conv
  obtain ⟨first,t,second,_⟩ := (ReportFamily.forSequence u).read_joint v inf lim
  exact ⟨p.1,first,t,second⟩

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open Set Cardinal PCF

-- No restriction on the splitting number. Use weak square only at
-- countable-cofinality singulars strictly below it.
example (ssh : ShelahStrong.{0})
    (sq : ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → WeakSquare χ)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_ssh_lists ssh (fun χ lt sing cf => .of_weakSquare (sq χ lt sing cf)) hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum

-- The two summable bounds apply to every intermediate extension.
example {K : SetIdeal ℕ} {s : Set ℕ}
    (base : PcfProject.Ideal.Le (ideal s) K) (bound : PcfProject.Ideal.Le K ceilingWidth) :
    ¬ Katetov K (summableIdeal lowerRate) ∧ ¬ Katetov (summableIdeal upperRate) K := by
  have le := le_of_almostSubset (almostSubset_of_subset (Set.empty_subset s))
  obtain ⟨_,a,_,b⟩ := envelope K (fun _ m => base _ (le _ m)) bound
  exact ⟨a,b⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum

namespace InfinitaryCombinatorics.MADTheory.History

open Invariants Cardinal

example (b : boundingNumber = ℵ₁) (large : ℵ₁ < sigmaK) (cuts : BinaryCuts) :
    HasFollower cuts :=
  ((selectsOmegaOne_iff_lt_sigmaK b.le).mpr large).hasFollower cuts

end InfinitaryCombinatorics.MADTheory.History

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal

example {J K L : SetIdeal ℕ} {A B : Set (Set ℕ)} {U : Set ℕ}
    (h : Pasted J K L U) (ha : MaximalMod J A) (hb : MaximalMod K B)
    (ok : (generatedMod L (pasteMod J K A B U)).IsProper) :
    (pasteMod J K A B U).Infinite :=
  (h.maximal ha hb).infinite_of_proper ok

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum

open Set Cardinal MADTheory in
-- The Fσ codes distinguish all maximal extensions in the same realization.
example : ∃ A B, (∀ s, MaximalMod (ideal s) (family A B s) ∧ #(family A B s) = 𝔠) ∧
    ∀ s t, Katetov (ideal s) (extension A B t) ↔ Katetov (extension A B s) (extension A B t) := by
  obtain ⟨A,B,h⟩ := maximal_spectrum
  exact ⟨A,B,fun s => ⟨h.maximal s,h.card s⟩,fun s t =>
    (h.orders s t).2.2.2.symm.trans (h.orders s t).2.2.1⟩

open Set MADTheory in
example {s : Set ℕ} {A : Set (Set ℕ)} (ha : MaximalMod (ideal s) A)
    (inf : s.Infinite) (t : Set ℕ) : ¬ Katetov (generatedMod (ideal s) A) (ideal t) :=
  fun map => inf (generated_extremes ha map).1

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum

namespace InfinitaryCombinatorics

open Set Cardinal PCF

-- The prescribed stationary sets may overlap, even coincide.
example {ν τ : Cardinal.{0}} (hn : ℵ₀ ≤ ν) (reg : τ.IsRegular) (gap : Order.succ ν < τ)
    (S : Bool → Set (Point τ)) (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → Bool),
      ∀ i E, IsClub E → Stationary {δ ∈ S i | ColoredSuccessorHits (f δ) c E} := by
  obtain ⟨f,c,_,_,hit⟩ := shelah_shared_finite_colors hn reg gap hs band Bool
  exact ⟨f,c,hit⟩

end InfinitaryCombinatorics

namespace InfinitaryCombinatorics.MADTheory

section
open Set SetIdeal Invariants Cardinal

example {I : Type} (J : I → SetIdeal ℕ) (A : I → Set (Set ℕ))
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (ha : ∀ i, ADMod (J i) (A i)) {D : ℕ → Set ℕ} (dec : Antitone D)
    (pos : ∀ i n, Positive (generatedMod (J i) (A i)) (D n))
    (size : #I < min dominatingNumber reapingNumber) :
    TwoDiagonals (fun i => generatedMod (J i) (A i)) D :=
  two_diagonals dec size fun i => (ha i).diagonal_packets (ad i) (fs i) dec (pos i)

-- Even if an initial positive trace is fixed, no bound on the
-- number of almost disjoint generators is needed here.
example {I : Type} (size : #I < pseudoIntersectionNumber)
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ} (ha : ADMod J A)
    (hj : Admissible J) (hf : FSigma J) (T : I → Set ℕ)
    (center : ∀ F : Set I, F.Finite →
      Positive (generatedMod J A) {k ∈ Y | ∀ i ∈ F, k ∈ T i}) :
    ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ ∀ i, AlmostSubset Z (T i) :=
  ha.positive_pseudo_of_lt_p hj hf size T center

example (hp : ℵ₁ < pseudoIntersectionNumber)
    (hc : 𝔠 = Order.succ (ℵ₁ : Cardinal.{0}))
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} (ad : Admissible J) (fs : FSigma J)
    (inf : A.Infinite) (hm : MaximalMod J A) :
    sigmaK = 𝔠 ∧ #A = 𝔠 := by
  obtain ⟨sigmaEq,_,_,sizes⟩ :=
    (omegaOneOrthogonalSelection_of_lt_p hp).continuum_equalities hc
  exact ⟨sigmaEq,sizes J A ad fs inf hm⟩

end

open Set SetIdeal in
example {L : SetIdeal ℕ} (ad : Admissible L) (tall : Tall L) (pi : PIdeal L)
    {C : ℕ → Set ℕ} {A : Set (Set ℕ)} (ha : ADMod (blockWidth C) A)
    (p : ℕ → ℕ) {X : Set ℕ} (live : Positive (generatedMod (blockWidth C) A) X) :
    ∃ Y ⊆ X, Positive (generatedMod (blockWidth C) A) Y ∧
      (L.restrictAlong p).Small (· ∈ Y) :=
  ha.width_small_image ad tall pi p X live

section
open Set Cardinal SetIdeal Invariants

-- The domains and maps are independent. Only the index answer is common.
example {I R : Type} {J : I → SetIdeal ℕ} {A : I → Set (Set ℕ)}
    {Y : I → Set ℕ} {p : I → ℕ → ℕ} {T : R → Set ℕ}
    (si : #I < pseudoIntersectionNumber) (sr : #R < pseudoIntersectionNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (ha : ∀ i, ADMod (J i) (A i))
    (center : ∀ i, ∀ s : Set R, s.Finite → Positive (generatedMod (J i) (A i))
      (Y i ∩ p i ⁻¹' {k | ∀ r ∈ s, k ∈ T r})) :
    ∃ Z, (∀ r, AlmostSubset Z (T r)) ∧
      ∀ i, Positive (generatedMod (J i) (A i)) (Y i ∩ p i ⁻¹' Z) := by
  obtain ⟨Z,_,h⟩ := joint_positive_traces (Y := Y) (p := p) (T := T) (X := univ)
    si sr ad fs ha (by simpa using center)
  exact ⟨Z,h⟩

-- One family, every member positive for every designated ideal.
example {I : Type} [Nonempty I] {J : I → SetIdeal ℕ}
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ (∀ i, MaximalMod (J i) A) ∧
      ∀ L : SetIdeal ℕ, Admissible L → FSigma L → MaximalMod L {a ∈ A | Positive L a} := by
  obtain ⟨A,_,mad,num,_,all,other⟩ := exists_common_positive_family pc size ad fs
  exact ⟨A,mad,num,all,other⟩

end

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate

open Set Cardinal Invariants PCF

example (b : ℵ₁ < boundingNumber)
    (ok : ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ → ¬ LowerCoverGap χ)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_critical_meeting b (fun χ lt hs cf gap => (ok χ lt hs cf gap).elim) hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate
