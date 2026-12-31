import InfinitaryCombinatorics

/-! 布尔值计算、迭代与单步力迫的保持性质。 -/

open Set Cardinal InfinitaryCombinatorics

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
    (UltraBase (B := Prop) (propFamily F) ↔ Invariants.UltrafilterBase F) ∧
    (Independent.MaxIndependent (B := Prop) (propFamily F) ↔ Maximal PaperLib.IsIndependentFamily F) :=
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

namespace InfinitaryCombinatorics.Forcing
open Cardinal

example : LaverProperty Laver.Algebra ∧ ¬ OmegaBounding Laver.Algebra :=
  ⟨Laver.laver,Laver.not_bounding⟩

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues Laver.Algebra ℵ₁ ∧ SplittingValues Laver.Algebra ℵ₁ ∧
    FamilyValues Laver.Algebra ℵ₁ := Laver.invariants_ch ch

example {h : ℕ → ℕ} (grow : Localizer.Grows h) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ LaverProperty (Localizer.Algebra h) ∧ FamilyValues (Localizer.Algebra h) ℵ₁ :=
  ⟨Localizer.not_laver grow,(Localizer.invariants_ch grow ch).2.2⟩

variable {P : Type} [Preorder P] {w : ℕ → ℕ}

example (grow : Localizer.Grows w) (cc : CCC P) :
    ProperOnClub (RelativeLocalizer.Stage P w) :=
  (RelativeLocalizer.ccc grow cc).properOnClub

example (v : ℕ → ℕ → Completion P) (hv : PartitionName v) :
    leStar (liftName RelativeLaver.projection.embed v) (RelativeLaver.real (P := P)) = ⊤ :=
  RelativeLaver.dominates v hv

example {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
    {Q : I → Type} [∀ i, Preorder (Q i)]
    {e : ∀ i, CompleteLatticeHom (Completion (Q i)) B}
    (limit : LongLimit e) (grow : Localizer.Grows w) (step : LongLimit.LocalizerSteps e w) :
    TailPair B (caught w) (Order.cof I) (Order.cof I) :=
  (limit.localizer grow step).1

end InfinitaryCombinatorics.Forcing
