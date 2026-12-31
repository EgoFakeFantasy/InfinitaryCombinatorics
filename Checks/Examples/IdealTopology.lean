import InfinitaryCombinatorics

/-! 理想归约、分划、拓扑刻画与布尔值名字。 -/

open Set Cardinal InfinitaryCombinatorics

namespace InfinitaryCombinatorics

-- Undeterminacy on an AD ideal forces maximality, not just AD.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (hu : ¬ SetIdeal.Laflamme.Determined (generatedIdeal A)) :
    MAD A := by
  exact ((MADTheory.game_undetermined_iff_ss ha).mp hu).mad ha

-- A Borel ideal is SS exactly when it contains an isomorphic
-- copy of the Fubini square, not merely a Katětov reduction.
example {J : SetIdeal ℕ} (hj : SetIdeal.Admissible J)
    (hb : MeasurableSet (SetIdeal.codes J)) :
    SetIdeal.ShelahSteprans J ↔ SetIdeal.CopyBelow SetIdeal.finiteSquare J := by
  rw [SetIdeal.Laflamme.borel_ss_iff hj hb]
  exact ⟨fun h => SetIdeal.finiteSquare_copy_of_not_weakP hj.1
    (fun hw => hw.not_finiteSquare h),fun h => h.kb.katetov⟩

section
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

end

section
open MADTheory SetIdeal

-- Every such family is a counterexample to the corresponding finite-to-one reduction.
example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ M : Set (Set ℕ), A ⊆ M ∧ MAD M ∧ ¬ KatetovBlass (generatedIdeal M) Conv.ideal := by
  obtain ⟨M,h,hm,hn⟩ := Conv.extension ha hc
  exact ⟨M,h,hm,fun r => hn r.katetov⟩

example : ∃ M : Set (Set ℕ), MAD M ∧ ¬ Katetov (generatedIdeal M) Conv.ideal :=
  Conv.exists_mad

end

open MADTheory SetIdeal Invariants.Cichon in
example {A : Set (Set ℕ)} (ha : MAD A) (hc : #A < covering category) :
    BlockSS A ↔ SS A := (blockSS_agree ha.1.1 hc).1

open MADTheory in
example {A : Set (Set ℕ)} {b : ℕ → Set ℕ} (ha : MAD A) (hb : BlockSeq b)
    (h : ∀ W : Set ℕ, W.Infinite → ¬ InIdeal A (⋃ i ∈ W, b i)) (n : ℕ) :
    {i | (b i).ncard ≤ n}.Finite :=
  (noCapture_iff.mpr h).width ha hb n

open SetIdeal MADTheory.BlockDensity in
example {A : Set (Set ℕ)} (h : MAD A) :
    ∃ E ⊆ A, E.Countable ∧ Katetov (generatedIdeal (A \ E)) densityZero := by
  obtain ⟨E,s,c,k⟩ := near_density h
  exact ⟨E,s,c,k.katetov⟩

section
open MADTheory SetIdeal

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ SS A ∧ ¬ Katetov (generatedIdeal A) densityZero := by
  obtain ⟨A,m,b,k,_⟩ := Residual.density_mad_ch ch
  exact ⟨A,m,fun e => b (omegaBlockSS_of_ss e).block,k⟩

-- One and the same MAD, not a disjunction of two examples.
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D, MAD D ∧ (∀ a ∈ D, densityZero.Small (· ∈ a)) ∧ OmegaBlockSS D ∧
      Tight D ∧ ¬ FinHurewicz (generatedIdeal D) ∧ ¬ SS D := by
  obtain ⟨D,hm,s,o,t,c,f⟩ := Dyadic.noncanjar_ch ch
  exact ⟨D,hm,s,o,t,fun h => c h.canjar,f⟩

end

section
open Forcing SetIdeal MADTheory
open scoped Forcing

example (J : SetIdeal Conv.Point) (h : Katetov J Conv.ideal) :
    Katetov J Sacks.trace := h.trans Conv.toTrace

example {A : Set (Set ℕ)} (ha : MAD A) (h : Katetov (generatedIdeal A) Conv.ideal) :
    ∃ v : ℕ → Sacks.Algebra, InfiniteName v ∧
      (⨅ a : A, finiteOn v a.val) ≠ ⊥ := by
  by_contra! bad
  exact Conv.of_sacks ha bad h

end

example (C D : MADTheory.RowPartition.Part) (h : MADTheory.RowPartition.Arrow C D) :
    MADTheory.RowPartition.Light C D ∧ MADTheory.RowPartition.Light D C :=
  ⟨h.light,h.reverse_light⟩

open scoped Forcing in
example (v : ℕ → Forcing.PartitionMAD.Algebra) :
    Forcing.infiniteValue v ≤ ⨆ a,
      Forcing.PartitionMAD.member a ⊓ Forcing.meetValue v a :=
  Forcing.PartitionMAD.maximal v

section
open scoped Forcing
open Forcing.PartitionMAD

example (p : Condition) (J : IdealTable) (h : Valid J p) (hc : CanjarAt J p) :
    ∃ q ≤ p, ∃ Y : Set ℕ, Y.Infinite ∧ Y ∈ MADTheory.Orthogonal p.family := by
  obtain ⟨q,hq,Y,_,pos,ho,_⟩ := (hc.pPositive h).thin h le_rfl h.proper
  exact ⟨q,hq,Y,h.infinite hq pos,ho⟩

example (p : Condition) (J : IdealTable) (h : Valid J p) (hc : CanjarAt J p)
    (X : ℕ → Set ℕ) (hx : ∀ i, Pos J p (X i)) :
    ¬ Pairwise (fun i j => Disjoint (X i) (X j)) := hc.no_rows h le_rfl hx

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

example (J : IdealTable) (p : Condition) (h : Valid J p) (hc : CanjarAt J p) :
    ∃ q ≤ p, ∃ U : IdealTable, Forcing.PartitionMAD.FreeUltra U q ∧
      ∃ v : ℕ → Forcing.Completion (Fiber J p),
        (projects h).embed (Forcing.cone q) ≤ Forcing.infiniteValue v ∧
        ∀ b : Set ℕ, (projects h).embed (Forcing.cone q ⊓ U b) ≤ Forcing.finiteOn v bᶜ := by
  obtain ⟨q,qp,_,_,_,_,u,_,inf,sub⟩ := hc.diagonal h le_rfl h.proper
  exact ⟨q,qp,_,u,_,inf,sub⟩

example (p : Condition) (hp : p.family.Infinite) : ¬ WeakAt p univ :=
  not_weak hp (valid_small hp).proper

example : ∃ p : Condition, GenericMADBelow p ∧
    inExtension (Forcing.cone p) ≤ ⨆ w : ℕ → CohenExtension, Forcing.infiniteValue w ⊓
      ⨅ b, (inExtension (small b))ᶜ ⊔ Forcing.finiteOn w b := by
  obtain ⟨p,hp,h⟩ := exists_seed
  exact ⟨p,h,cohen_destruction hp⟩

end

open SetIdeal Forcing Forcing.MadMathias in
open scoped NNReal in
example {u v : ℕ → ℝ≥0}
    (pu : (summableIdeal u).IsProper) (tu : Tall (summableIdeal u))
    (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v))
    (A : Set (Set ℕ)) :
    MadMiller.Destroys (generatedIdeal A) (⊤ : SeriesAlgebra u) ↔
      MadMiller.Destroys (generatedIdeal A) (⊤ : SeriesAlgebra v) :=
  series_mad_top pu tu pv tv _

open MADTheory.Parametrized in
example (h : DiamondD) : DiamondB := diamondB_of_diamondD h

open MADTheory.Parametrized in
example (u : History) (g : Seq) : Window u g ∈ MADTheory.Orthogonal (range u) :=
  window_orthogonal g

open MADTheory.Parametrized in
example {A : Set (Set ℕ)} {i : MADTheory.Parametrized.Index} (d : Listing A i) :
    Measurable (readCost d) := measurable_readCost d

open MADTheory.Parametrized in
example {D : Set (Set ℕ)} (h : Prepared Often D) : AlmostStronglySeparable D :=
  h.often

open MADTheory.Parametrized in
example (h : DiamondD) :
    ∃ D, MAD D ∧ #D = ℵ₁ ∧ SetIdeal.Raving (generatedIdeal D) ∧ SS D := raving_mad h

example {J : SetIdeal ℕ} (h : SetIdeal.FiniteSquareLike J) : SetIdeal.DenseHit J :=
  h.denseHit

open Forcing in
example {A : Set (Set ℕ)} (h : SetIdeal.FiniteSquareLike (generatedIdeal A))
    (I : Type) {v : ℕ → Completion (Cohen.Poset I)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  (Cohen.resistant_of_finiteSquareLike h I).family hv

open Forcing in
example (W : Set (List Bool)) :
    Cohen.trace.Small (· ∈ W) ↔ IsMeagre (Sacks.visits W) :=
  Cohen.trace_small

open Forcing in
example {J : SetIdeal ℕ} (h : ¬ SetIdeal.DenseHit J) :
    ∃ v : ℕ → Completion (Cohen.Poset ℕ), InfiniteName v ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → finiteOn v a = ⊤ := by
  obtain ⟨_,_,g,s⟩ := Cohen.labels_of_not_denseHit h
  exact Cohen.destroy_of_labels g s

example {A : Set (Set ℕ)} (h : MAD A) :
    MADTheory.CohenIndestructible A ↔ ¬ SetIdeal.Katetov (generatedIdeal A) Forcing.Cohen.trace :=
  Forcing.Cohen.indestructible_iff_no_trace h

example (y : Forcing.Sacks.Space) : Continuous (Forcing.Sacks.cube y) :=
  Forcing.Sacks.cube_continuous y

example {W : Set (List Bool)} (h : Forcing.Sacks.trace.Small (· ∈ W)) :
    IsMeagre (⋂ m, closure (Forcing.Sacks.tailVisits W m)) :=
  Forcing.Sacks.trace_bad_small h

example {g : Forcing.Sacks.Space → Forcing.Sacks.Space} (i : Function.Injective g) :
    SetIdeal.Positive Forcing.Sacks.trace (Forcing.Sacks.nodes g) :=
  Forcing.Sacks.nodes_positive i

open scoped Forcing in
example (h : SetIdeal.covering Invariants.Cichon.category = 𝔠) :
    ∃ D, MAD D ∧ ∀ (v : ℕ → Forcing.Sacks.Algebra) (p : Forcing.Sacks.Algebra),
      p ≤ Forcing.infiniteValue v → (∀ a ∈ D, p ≤ Forcing.finiteOn v a) → p = ⊥ :=
  Forcing.Sacks.mad_of_cov_category h

section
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

end

open MADTheory.TailBlocks in
example (hd : Invariants.dominatingNumber = ℵ₁) :
    ∃ S : Index → Set ℕ, Tail S := exists_tail hd

open SetIdeal Forcing MADTheory.TailBlocks in
example (hd : Invariants.dominatingNumber = ℵ₁) :
    ∃ S : Index → Set ℕ, Tail S ∧ ∀ J : SetIdeal ℕ, Admissible J → HurewiczCodes J →
      MadMathias.Tail.Preserves (MadMathias.smallFamily J) S := by
  obtain ⟨S,hS⟩ := exists_tail hd
  exact ⟨S,hS,fun _ a h => (MadMathias.Tail.ideal_preserves a h hS).2⟩

open Forcing SetIdeal in
example {B : Type} [CompleteBooleanAlgebra B] {p : B} {I J : SetIdeal ℕ}
    (ai : Admissible I) (aj : Admissible J) (hij : Katetov I J)
    (h : MadMiller.Destroys J p) : MadMiller.Destroys I p :=
  (IdealEscape.destroyed_iff ai).mp
    (((IdealEscape.destroyed_iff aj).mpr h).of_katetov hij)

open Forcing MADTheory in
example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ w : ℕ → Completion Hechler.Poset, InfiniteName w ∧
      (⨅ a : A, finiteOn w a.val) = ⊤ := by
  obtain ⟨w,h,m⟩ := IdealEscape.hechler ha.1
  exact ⟨w,infiniteValue_iff.mp (top_unique h),top_unique
    (le_iInf fun a : A => m _ (inIdeal_of_mem a.property))⟩

open Forcing SetIdeal in
example : ¬ WeakPIdeal MadLaver.trace :=
  fun h => h.not_finiteSquare MadLaver.square_below

open Forcing IdealEscape in
example {B : Type} [CompleteBooleanAlgebra B] {p : B}
    (d : Destroyed MadLaver.trace p) {A : Set (Set ℕ)} (ha : MAD A) :
    MadMiller.Destroys (generatedIdeal A) p := by
  obtain ⟨v,hv⟩ := square_iff.mp ((MadLaver.trace_iff_square p).1.mp d)
  exact hv.ad ha.1

example {I : SetIdeal ℕ} (hi : SetIdeal.Admissible I) (w : SetIdeal.WeakPIdeal I)
    (e : ℕ → Set ℕ) (h : ∀ i, I.Small (· ∈ e i)) :
    ∃ y, SetIdeal.Positive I y ∧ ∀ i, (y ∩ e i).Finite :=
  w.escape_countable hi e h

example : R0.AlmostDisjoint (range MADTheory.TightGrid.cell) :=
  MADTheory.TightGrid.cells_ad

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D : Set (Set ℕ), MAD D ∧ SetIdeal.FiniteSquareLike (generatedIdeal D) ∧
      ¬ MADTheory.Tight D :=
  MADTheory.TightGrid.square_not_tight_ch ch

section
open SetIdeal

example {J : SetIdeal ℕ} (h : J.FinRamsey) : J.PositiveTrees := h.positiveTrees

example {J : SetIdeal ℕ} (hj : J.Admissible) (an : MeasureTheory.AnalyticSet J.codes)
    (h : J.PositiveTrees) : J.FinSelective :=
  (analytic_finSelective_iff hj an).mpr (h.countable_of_analytic an)

end

open SetIdeal Invariants.Cichon in
example {J : SetIdeal ℕ} (hj : J.Admissible) (an : MeasurableSet J.codes)
    (h : ¬ J.dual.IsCountablyGenerated) : covering category ≤ cofinality J :=
  borel_cov_le_cof hj an h

open Forcing.MadMathias in
example {F : Filter ℕ} [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) (h : NoED (generators F)) :
    ∃ D : Set (Poset (generators F) univ), D.Countable ∧ ∀ p, ∃ q ∈ D, q ≤ p :=
  (borel_noED_iff_dense free b).mp h

open Forcing Forcing.MadMathias in
example {F : Filter ℕ} [F.NeBot] (free : F ≤ Filter.cofinite)
    (b : MeasurableSet (filterCodes F)) (h : NoED (generators F)) :
    Nonempty (Completion (Poset (generators F) univ) ≃o Completion (Cohen.Poset ℕ)) :=
  cohen_of_borel_noED free b h

example {A : Set (Set ℕ)} {P : Set MADTheory.PsiRepair.Pair}
    (h : MADTheory.PsiRepair.System A P) (C : Set ℕ) :
    ∃ B D, A ⊆ B ∧ C ⊆ D ∧ MADTheory.PsiRepair.System B (insert (C,D) P) :=
  h.extend C

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ B, A ⊆ B ∧ MAD B ∧ TBE.PsiSpace.AlmostNormal B ∧ ¬ NormalSpace (TBE.PsiSpace B) :=
  TBE.PsiSpace.almostNormal_extension_ch ch ha hc

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ TBE.PsiSpace.AlmostNormal A ∧ ¬ NormalSpace (TBE.PsiSpace A) :=
  TBE.PsiSpace.exists_almostNormal_mad_ch ch

section
open TBE.PsiSpace MADTheory Forcing TopologicalSpace

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠) :
    IsTopologicalBasis {s : Set (remainder A) | IsClopen s} :=
  (sacks_zero_dimensional ha (fun _ => Sacks.preserves_small ha small)).2

example {A : Set (Set ℕ)} (h : Tight A)
    (no : ∀ (B : Set A) (D : Set ℕ), Partitions B D → B.Finite ∨ (Bᶜ : Set A).Finite) :
    ∃ x : PsiBeta A, remainder A = {x} :=
  (sacks_one_point_iff h.weaklyTight.mad (fun _ => Sacks.preserves_mad h)).mpr no

end

example {A : Set (Set ℕ)} {Y : Type} (q : A → Y)
    (h : MADTheory.Grouping.Binary q) : IsClosedMap (MADTheory.Grouping.project q) :=
  MADTheory.Grouping.project_closed q h.finite

section
open TBE TBE.PsiSpace MADTheory Invariants TopologicalSpace

example {A : Set (Set ℕ)} (h : MAD A) :
    ∃ B, MAD B ∧ BinaryImage A B ∧ IsTopologicalBasis {s : Set (remainder B) | IsClopen s} := by
  obtain ⟨B,hb,i,_,k,_⟩ := exists_binary_image h
  exact ⟨B,hb,i,k⟩

example {A : Set (Set ℕ)} (h : MAD A) (e : almostDisjointnessNumber = 𝔠) :
    ∃ B, Mrowka B ∧ ∀ s, InIdeal B s ↔ InIdeal A s := by
  obtain ⟨B,hb,k⟩ := exists_mrowka_image h e
  exact ⟨B,hb,k.1⟩

end

example {B : Type} [CompleteBooleanAlgebra B]
    (h : Forcing.OmegaBounding B) {p : B} (hp : p ≠ ⊥) :
    ¬ Forcing.IdealEscape.Destroyed Forcing.MadMiller.trace p :=
  Forcing.MadMiller.bounding_preserves_trace h hp

example {B : Type} [CompleteBooleanAlgebra B] {p : B} {J : SetIdeal ℕ}
    (adm : SetIdeal.Admissible J) (tall : SetIdeal.Tall J)
    (hd : Forcing.MadMiller.Destroys J p) :
    Forcing.IdealEscape.Destroyed Forcing.Sacks.trace p :=
  Forcing.Sacks.trace_of_tall adm tall ((Forcing.IdealEscape.destroyed_iff adm).mpr hd)

example {A : Set (Set ℕ)} {W : Set (List Bool)} (pos : SetIdeal.Positive Forcing.Sacks.trace W) :
    SetIdeal.KatetovBlass (generatedIdeal A) (Forcing.Sacks.trace.localize (· ∈ W)) ↔
      SetIdeal.KatetovBlass (generatedIdeal A) Forcing.Sacks.trace :=
  Forcing.Sacks.uniform_kb_iff pos

open Forcing Forcing.StemIteration in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ C : Presentation (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType (· ≠ ·),
      C.ContinuumValue ∧ MADValue C.Algebra ℵ₁ ∧ SharedValues C.Algebra (Order.succ ℵ₁) := by
  obtain ⟨_,_,_,_,C,joint⟩ := ed_aleph_two_mad ch
  exact ⟨C,joint.2.1,joint.1.2.2,joint.2.2.2.2.2.1⟩

end InfinitaryCombinatorics
