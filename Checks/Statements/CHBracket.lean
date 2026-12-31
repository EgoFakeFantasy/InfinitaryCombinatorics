import InfinitaryCombinatorics
import Formalizations.CHBracket

/-! 逐项检查括号划分论文的陈述、编码与主结论。 -/

open Set Cardinal R0

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Cubical

-- Every subset of the indicated cardinality and every natural colour.
example : Question ↔ (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ c : PairColoring OmegaTwo ℕ,
    ∀ s : Set OmegaTwo, #s = ℵ₁ → ∀ k, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k) :=
  question_iff

-- The large cardinal, the actual completion, and the quantifiers over names.
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    {Y : Type} [Nonempty Y] [Finite Y] (v : ColorName (Stage κ) (B κ) Y)
    (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ a c : Y,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c :=
  m.two v b hb

example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (v : ColorName (Stage κ) (B κ) ℕ) (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ r : Fin 3, ∀ n : ℕ,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ⊓ v.cell i j (3 * n + r.val) = ⊥ :=
  residue_avoided m.two v b hb

-- One and the same pure membership sentence and its literal negation.
example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    ¬ Derives ZFC Object.question ∧
    ¬ Derives ZFC ⟨.neg Object.question.formula,Object.question.freeClosed⟩ :=
  Object.question_undecided h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert Object.strong
      (YesMetaZFC.SetTheory.Theory.insert Object.continuumTwo ZFC)) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert (Object.negate Object.strong)
      (YesMetaZFC.SetTheory.Theory.insert Object.continuumTwo ZFC)) ∧
    (¬ Derives (Object.add Object.continuumTwo ZFC) Object.strong ∧
      ¬ Derives (Object.add Object.continuumTwo ZFC) (Object.negate Object.strong)) :=
  (Object.independence h).1

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    ¬ Derives (Object.add Object.notCH ZFC) Object.strong ∧
    ¬ Derives (Object.add Object.notCH ZFC) (Object.negate Object.strong) :=
  (Object.independence h).2.1.2.2

example : Consistent (YesMetaZFC.SetTheory.Theory.insert Object.allColors ZFC) :=
  Object.ProductModel.consistent

-- The quantifiers over the number of colours, the relation, the
-- large subset and both witnesses all live inside the same structure.
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (w k c : M.Domain) : Object.AllFinite_d I w k c ↔
    ∀ d, M.mem d w → (∃ e, M.mem e d) → ∀ R, Object.Paint_d I d c R →
      ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧
      ∃ a, M.mem a d ∧ ∃ b, M.mem b d ∧ ∀ x, M.mem x A → ∀ y, M.mem y A →
        x ≠ y → Object.Edge_d I R x y a ∨ Object.Edge_d I R x y b := Iff.rfl

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC))) :=
  Object.measurable_full h

example : Derives ZF
    ⟨.imp Object.twoColors.formula (.neg Object.strong.formula),
      Object.twoColors.freeClosed,Object.strong.freeClosed⟩ := Object.finite_imp_zf

example : Derives ZF (Object.implies Object.continuumTwo Object.notCH) :=
  Object.continuum_imp

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.twoColors ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.twoColors ∧
    Object.Splits ZFC Object.twoColors := Object.measurable_finite_splits h

-- Compare arbitrary presentations of the same countable support
-- recursion at every cut, including the complete embeddings.
example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] (T : System.{0} (WithTop Λ))
    (h : CS.Iterates T D) :
    ∃ e : ∀ t, Forcing.Completion (Plan D t) ≃o T.BA t,
      ∀ s t, ∀ l : s ≤ t, ∀ x,
        e t (Plan.includeAt D l x) = T.incl l (e s x) := CS.compareCharts h

-- Both name forcings are explicit, in the stated order.
example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] {i : Λ} {t : WithTop Λ}
    (h : NextCut i t) :
    ∃ e : Forcing.Completion (CollapseStep (Trees.Step (Plan D (↑i : WithTop Λ)))
        OmegaOne (D i)) ≃o Forcing.Completion (Plan D t),
      ∀ b : Forcing.Completion (Plan D (↑i : WithTop Λ)),
        e (CollapseStep.projection.embed (Trees.Step.projection.embed b)) =
          Plan.includeAt D h.lt.le b := ⟨Plan.nextIso h,Plan.next_commutes h⟩

example {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (D : Λ → Type) [∀ i, Inhabited (D i)] {t : WithTop Λ} (h : Plan.LimitCut t) :
    ∃ e : Forcing.Completion (Plan.Threads D t) ≃o Forcing.Completion (Plan D t),
      ∀ (v : Plan.Threads D t) (i : Iio t),
        Forcing.project (Plan.includeAt D (mem_Iio.mp i.property).le)
          (e (Forcing.cone v)) = v.val i := ⟨Plan.limitIso h,Plan.limit_projects h⟩

-- The actual check names of the ground ordinals are fixed.
open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧
    Object.atValue (A := T.BA ⊤) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
    sentence (T.BA ⊤) Object.fullCountermodel = ⊤ := Object.iteration_result m T h

-- The reverse direction uses an actual homogeneous subset of exact size.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (z : M.Models ZFC) {w k c R} (hw : M.IsOmega w) (hk : FirstUncountable_d I w k)
    (hc : NextCard_d I k c) (h : Object.CH_d I) (paint : Object.Paint_d I w c R) :
    ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧ ∃ n, M.mem n w ∧
      ∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y → Object.Edge_d I R x y n :=
  Object.ch_homogeneous I z hw hk hc h paint

example : Derives ZFC (Object.implies Object.strong Object.notCH) :=
  Object.strong_imp_notCH
example : Derives ZFC (Object.implies Object.ch Object.twoColors) :=
  Object.ch_imp_finite
example : Derives ZF
    (Object.iffSentence Object.ch (ch_sentence_l kpair_convention_l)) :=
  Object.native_ch_zf

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.strong :=
  Object.native_notCH_splits h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits ZFC (Object.iffSentence Object.notCH Object.strong) :=
  Object.equivalence_splits h

-- Sharpness uses a single colouring and exactly two distinct labels.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) :
    Object.Binary_d I ↔ ∃ w k c, M.IsOmega w ∧ FirstUncountable_d I w k ∧
      NextCard_d I k c ∧ ∃ d, M.mem d w ∧
        (∃ a, M.mem a d ∧ ∃ b, M.mem b d ∧ a ≠ b ∧ ∀ n, M.mem n d → n = a ∨ n = b) ∧
        ∃ R, Object.Paint_d I d c R ∧ ∀ A, M.MemberSubset A c →
          M.Equinumerous I k A → ∀ n, M.mem n d →
            ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ x ≠ y ∧ Object.Edge_d I R x y n := Iff.rfl

example : Derives ZFC (Object.iffSentence Object.binaryStrong Object.notCH) :=
  Object.binary_iff_notCH

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.binaryStrong (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC)))) :=
  Object.measurable_sharp h

-- Over bare ZFC the CH model suffices for the opposite sign.
-- None of the following statements has a large cardinal hypothesis.
example : Object.Splits ZFC Object.strong ∧ Object.Splits ZFC Object.twoColors ∧
    Object.Splits ZFC Object.binaryStrong := Object.over_zfc

example : Consistent (Object.add Object.strong (ZFC_not_CH kpair_convention_l)) :=
  Object.positive_background.2.1

example : ¬ Derives ZFC (Object.negate Object.question) :=
  Object.positive_question.2.1

-- A colouring is now an actual set function. Its domain is exactly
-- the collection of unordered pairs of distinct vertices.
open Forcing.Boolean in
example {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (d k c : M.Domain) : Object.Unordered.Spectrum_d I d k c ↔
    ∃ E, (∀ u, M.mem u E ↔
      ∃ x, M.mem x c ∧ ∃ y, M.mem y c ∧ x ≠ y ∧ ∀ z, M.mem z u ↔ z = x ∨ z = y) ∧
      ∃ F, M.IsSetFunctionFromTo I F E d ∧
        ∀ A, M.MemberSubset A c → M.Equinumerous I k A → ∀ n, M.mem n d →
          ∃ u, M.mem u E ∧ M.MemberSubset u A ∧ M.PairMember I u n F := Iff.rfl

example : Derives ZF
    (Object.iffSentence Object.Unordered.question Object.question) :=
  Object.Unordered.conversions.2.2.2

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC (Object.implies (not_ch_sentence_l kpair_convention_l)
      Object.Unordered.strong) := Object.Unordered.independence h

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
      (Object.add (Object.negate Object.Unordered.strong)
        (Object.add Object.continuumTwo ZFC)))) := Object.Unordered.sharp h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧ Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ := Object.Unordered.iteration m T h

-- Exact agreement with the small graph universe. All native subsets
-- and all native maps on the presented sets are represented there.
open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.question ↔
    (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀) :=
  Native.literal

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.finite ↔
    ∀ d : ℕ, 0 < d → TwoBound OmegaTwo (Fin d) ℵ₁ :=
  Native.literal_finite

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.binary ↔
    ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ 2 := Native.literal_binary

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.continuumTwo ↔
    (𝔠 : Cardinal.{0}) = Order.succ ℵ₁ := Native.continuum_two

example (κ : Cardinal.{0}) :
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d Native.I (Native.Measures.base κ) ↔
      Nonempty (MeasureAt κ) := Native.measurable_iff κ

open Constructible.Universe in
example : V.{0}.SatisfiesSentence Native.hasMeasure ↔ ∃ κ, Nonempty (MeasureAt κ) :=
  Native.measure_sentence

-- The subset and the residue are chosen before the quotient.
open Constructible.Universe in
example : V.{0}.SatisfiesSentence Object.Unordered.missingClass ↔
    ∀ f : PairColoring OmegaTwo ℕ, ∃ s : Set OmegaTwo, #s = ℵ₁ ∧
      ∃ r : Fin 3, ∀ q : ℕ, f.Omits s (3*q+r.val) := Native.literal_residues

example : Derives ZF (Object.implies Object.Unordered.finite Object.Unordered.missingClass) ∧
    Derives ZF (Object.implies Object.Unordered.missingClass
      (Object.negate Object.Unordered.strong)) :=
  ⟨Object.Unordered.finite_imp_class,Object.Unordered.class_imp_negative⟩

example : Derives ZFC (Object.implies Object.Unordered.strong
      (not_ch_sentence_l kpair_convention_l)) ∧
    Derives ZFC (Object.iffSentence Object.Unordered.binary
      (not_ch_sentence_l kpair_convention_l)) :=
  ⟨Object.Unordered.reverse_ch,Object.Unordered.threshold⟩

example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.counterexample h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.iteration_class (Object.iteration_result m T h)

-- A single subset parameter. Closure is for actual sequences of
-- every shorter ordinal length, with literal agreement on subsets of κ.
example {κ : Cardinal.{0}} : IsStronglyRamsey κ ↔
    ℵ₀ < κ ∧ ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet →
      ∃ C : Ramsey.Witness κ, x ∈ C.W.U := Iff.rfl

example {κ : Cardinal.{0}} (C : Ramsey.Witness κ) :
    C.W.U.card = κ ∧ κ.ord.toZFSet ∈ C.W.U ∧
      (∀ (i : Stage κ) (f : Set.Iio i → ZFSet.{0}), (∀ a, f a ∈ C.W.U) →
        ZFSet.range (fun a => ZFSet.pair (Ramsey.idx a.val) (f a)) ∈ C.W.U) ∧
      (∀ i : Stage κ, C.e.j (Ramsey.idx i) = Ramsey.idx i) ∧
      κ.ord.toZFSet ∈ C.e.j κ.ord.toZFSet ∧
      ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ C.W.U ↔ x ∈ C.V.U) :=
  ⟨C.size,C.base,C.closed,C.fixed,C.moves,C.preserves⟩

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    κ.IsInaccessible ∧ ∀ D : Set (Operation κ), #D ≤ κ → ∃ M : Hull κ,
      ∀ d ∈ D, ∀ f : ℕ → Stage κ → Stage κ, (∀ n, f n ∈ M.S) →
        (fun i => d (fun n => f n i)) ∈ M.S :=
  ⟨h.hasHulls.inaccessible,h.hasHulls.enough⟩

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) [OrderBot (Stage κ)]
    {Y : Type} [Nonempty Y] [Finite Y] (v : ColorName (Stage κ) (B κ) Y)
    (b : B κ) (hb : b ≠ ⊥) :
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ), ∃ a c : Y,
      ∀ α β, α ≠ β → ∀ i j,
        d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c :=
  Object.ramsey_two h v b hb

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    ¬ Derives ZFC Object.question ∧
    ¬ Derives ZFC ⟨.neg Object.question.formula,Object.question.freeClosed⟩ :=
  Object.ramsey_undecided h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.strong ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.strong ∧
    Object.Splits ZFC Object.question :=
  Object.ramsey_independence h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC))) :=
  Object.ramsey_full h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.twoColors ∧
    Object.Splits (Object.add Object.notCH ZFC) Object.twoColors ∧
    Object.Splits ZFC Object.twoColors := Object.ramsey_finite_splits h

example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : IsStronglyRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Object.IterationConclusion κ (T.BA ⊤) := Object.ramsey_iteration m T h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.binaryStrong (Object.add Object.twoColors
      (Object.add (Object.negate Object.strong) (Object.add Object.continuumTwo ZFC)))) :=
  Object.ramsey_sharp h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits ZFC (Object.iffSentence Object.notCH Object.strong) :=
  Object.ramsey_equivalence h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.strong := Object.ramsey_native h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  Object.Unordered.ramsey_independence h

example {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.ramsey_counterexample h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : IsStronglyRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧ Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
      sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.ramsey_iteration m T h

-- The implication between the two hypotheses uses neither normality nor
-- an elementary embedding supplied as an additional premise.
example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    ℵ₀ < κ ∧ ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet →
      ∃ C : Ramsey.Witness κ, x ∈ C.W.U :=
  h.stronglyRamsey

example {κ : Cardinal.{0}} (m : MeasureAt κ) (x : ZFSet.{0})
    (s : Set ZFSet.{0}) (size : #s ≤ Cardinal.lift.{1} κ)
    (hx : x ∈ s) (trans : ∀ a ∈ s, ∀ b ∈ a, b ∈ s) :
    ∃ C : Ramsey.Witness κ, x ∈ C.W.U :=
  m.reflect x ⟨s,size,hx,trans⟩

example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent Object.Unordered.countertheory :=
  Object.Unordered.ramsey_counterexample h.stronglyRamsey

-- Only countable external closure and true internal sequences of subsets.
example {κ : Cardinal.{0}} : Ramsey.SectionNine κ ↔
    κ.IsInaccessible ∧ ∀ a : ZFSet.{0}, Ramsey.Reflection.Light κ a →
      ∃ W : Ramsey.World, W.U.card = κ ∧ W.hasWellOrders ∧ a ∈ W.U ∧
        κ.ord.toZFSet ∈ W.U ∧ ZFSet.vonNeumann κ.ord ∈ W.U ∧
        (∀ f : ℕ → ZFSet.{0}, (∀ n, f n ∈ W.U) →
          ZFSet.range (fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n)) ∈ W.U) ∧
        ∃ m : Ramsey.ModelMeasure W κ, m.Normal := Iff.rfl

example {κ : Cardinal.{0}} {W : Ramsey.World} (m : Ramsey.ModelMeasure W κ) :
    (∀ A ∈ m.large, Ramsey.subsetCode A ∈ W.U) ∧
    (∀ (k : Stage κ) (v : Set.Iio k → Set (Stage κ)),
      ZFSet.range (fun a => ZFSet.pair (Ramsey.idx a.val) (Ramsey.subsetCode (v a))) ∈ W.U →
        (∀ i, v i ∈ m.large) → (⋂ i, v i) ∈ m.large) ∧
    (∀ v : Stage κ → Set (Stage κ),
      ZFSet.range (fun i => ZFSet.pair (Ramsey.idx i) (Ramsey.subsetCode (v i))) ∈ W.U →
        Ramsey.subsetCode {i | v i ∈ m.large} ∈ W.U) :=
  ⟨m.internal,m.complete,m.amenable⟩

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (a : Ramsey.SectionNine κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    (Nontrivial (T.BA ⊤) ∧ Object.exactValue (T.BA ⊤) κ = ⊤ ∧
      (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
      sentence (T.BA ⊤) Object.fullCountermodel = ⊤) ∧
    Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.sectionNine a T it

example {κ : Cardinal.{0}} (h : Ramsey.LocalMeasures κ) :
    Consistent (Object.add Object.Unordered.missingClass
      (Object.add Object.Unordered.binary (Object.add Object.Unordered.finite
        (Object.add (Object.negate Object.Unordered.strong)
          (Object.add Object.continuumTwo ZFC))))) := Object.Unordered.local_counterexample h

example {κ : Cardinal.{0}} (h : Ramsey.SectionNine κ) :
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  (Object.Unordered.sectionNine_independence h).2

-- One common host at each chosen height and all subsets as parameters.
example {κ : Cardinal.{0}} : Ramsey.OmegaOneRamsey κ ↔
    ℵ₀ < κ ∧ ∀ ρ : Cardinal.{0}, ∃ θ > ρ, θ.IsRegular ∧
      ∃ V : Ramsey.World, (∀ x, x ∈ V.U ↔ ∃ c < θ, Ramsey.Reflection.Light c x) ∧
        ∀ A : ZFSet.{0}, A ⊆ κ.ord.toZFSet → ∃ M : Ramsey.Part V, M.X.card = κ ∧
          M.Indexed κ ∧ A ∈ M.X ∧ M.closed ∧ Nonempty (M.Embedding κ) := Iff.rfl

example {κ : Cardinal.{0}} {V : Ramsey.World} {M : Ramsey.Part V}
    (s : M.Indexed κ) (J : M.Embedding κ) :
    (∀ i : Stage κ, J.j (Ramsey.idx i) = Ramsey.idx i) ∧
      κ.ord.toZFSet ∈ J.j κ.ord.toZFSet ∧
    (∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ M.X ↔ x ∈ J.N.U)) ∧
    (∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ M.W.U ↔ x ∈ J.N.U)) :=
  ⟨J.fixed,J.moves,J.preserves,(J.seed s).preserves⟩

example {κ : Cardinal.{0}} {V : Ramsey.World} {M : Ramsey.Part V}
    (d : Ramsey.NormalFamily M.X κ) (s : M.Indexed κ) (u : ℵ₀ < κ) (c : M.closed) :
    (d.measure s u).Normal ∧ WellFounded d.below ∧ M.W.omegaClosed :=
  ⟨d.induced_normal s u,d.good s u c,s.omegaClosed u c⟩

example {κ : Cardinal.{0}} (S : Ramsey.InternalPower.Source κ) :
    S.world.M.Models Ramsey.Minus ∧
    (∀ i : Stage κ, S.j (Ramsey.idx i) = Ramsey.idx i) ∧
    S.collapse S.diag = κ.ord.toZFSet ∧ κ.ord.toZFSet ∈ S.j κ.ord.toZFSet ∧
    ∀ x : ZFSet.{0}, x ⊆ κ.ord.toZFSet → (x ∈ S.W.U ↔ x ∈ S.world.U) :=
  ⟨S.world.theory,S.fixed,S.diagonal,S.moves,S.seed.preserves⟩

example {κ : Cardinal.{0}} :
    (Ramsey.OmegaOneRamsey κ ↔ Ramsey.OmegaOneRamseyFilter κ) ∧
    (Ramsey.OmegaOneRamseyFilter κ → Ramsey.SectionNine κ) ∧
    (Ramsey.OmegaOneRamsey κ → Ramsey.SectionNine κ) ∧
    (IsStronglyRamsey κ → Ramsey.SectionNine κ) :=
  ⟨Ramsey.omegaOne_iff_filter,Ramsey.OmegaOneRamseyFilter.sectionNine,
    Ramsey.OmegaOneRamsey.sectionNine,Ramsey.sectionNine_of_strong⟩

example {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    IsStronglyRamsey κ ∧ Ramsey.OmegaOneRamsey κ ∧ Ramsey.OmegaOneRamseyFilter κ ∧
      Ramsey.FilterReflection κ ∧ Ramsey.SectionNine κ ∧ Ramsey.LocalMeasures κ :=
  h.all_sources

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (a : Ramsey.OmegaOneRamsey κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    (Nontrivial (T.BA ⊤) ∧ Object.exactValue (T.BA ⊤) κ = ⊤ ∧
      (∀ C : Type, Finite C → Nonempty C → BooleanTwo (Stage κ) (T.BA ⊤) C) ∧
      sentence (T.BA ⊤) Object.fullCountermodel = ⊤) ∧
    Object.Unordered.atPairs (A := T.BA ⊤)
      (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
    sentence (T.BA ⊤) Object.Unordered.missingClass = ⊤ :=
  Object.Unordered.omegaOne_iteration a T it

example {κ : Cardinal.{0}} (h : Ramsey.OmegaOneRamseyFilter κ) :
    Consistent Object.Unordered.countertheory ∧
    Object.Splits (Object.add Object.continuumTwo ZFC) Object.Unordered.strong ∧
    Object.Splits (ZFC_not_CH kpair_convention_l) Object.Unordered.strong ∧
    Object.Splits ZFC Object.Unordered.question :=
  Object.Unordered.filter_independence h

-- The domain consists of two-element sets and the spectrum is an ordinary image.
open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.question ↔
    (𝔠 ≠ (ℵ₁ : Cardinal.{0}) → ∃ f : {p : Set OmegaTwo // p.encard = 2} → ℕ,
      ∀ A : Set OmegaTwo, #A = ℵ₁ → f '' {p | p.val ⊆ A} = Set.univ) :=
  question_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.strong ↔
    ∃ f : Edges OmegaTwo → ℕ, ∀ A : Set OmegaTwo, ¬ A.Countable →
      f '' {p | p.val ⊆ A} = Set.univ :=
  strong_on_uncountable

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.finite ↔
    ∀ d : ℕ, 0 < d → ∀ f : Edges OmegaTwo → Fin d, ∃ A : Set OmegaTwo,
      #A = ℵ₁ ∧ (f '' {p | p.val ⊆ A}).encard ≤ 2 :=
  finite_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.binary ↔
    ∃ f : Edges OmegaTwo → Bool, ∀ A : Set OmegaTwo,
      #A = ℵ₁ → f '' {p | p.val ⊆ A} = Set.univ :=
  binary_on_pairs

open Constructible.Universe EdgeImages in
example : V.{0}.SatisfiesSentence Object.Unordered.missingClass ↔
    ∀ f : Edges OmegaTwo → ℕ, ∃ A : Set OmegaTwo, #A = ℵ₁ ∧
      ∃ r : Fin 3, ∀ q : ℕ, 3*q+r.val ∉ f '' {p | p.val ⊆ A} :=
  residues_on_pairs

-- The two signs use the same two background assumptions.
open Object in
example {κ : Cardinal.{0}} (h : Nonempty (MeasureAt κ)) :
    Consistent (add Unordered.question (add Unordered.strong
      (add continuumTwo (ZFC_not_CH kpair_convention_l)))) ∧
    Consistent (add (negate Unordered.question) (add Unordered.missingClass
      (add Unordered.binary (add Unordered.finite (add (negate Unordered.strong)
        (add continuumTwo (ZFC_not_CH kpair_convention_l))))))) ∧
    Object.Splits (add continuumTwo (ZFC_not_CH kpair_convention_l)) Unordered.strong ∧
    Object.Splits ZFC Unordered.question := Object.Joint.measurable h

open Forcing.Boolean in
example {κ : Cardinal.{0}} [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    ∀ b : T.BA ⊤, b ≠ ⊥ →
      ∃ U : Point (T.BA ⊤), U.holds b ∧ U.model.Models Object.Joint.negative :=
  (Object.Joint.all_presentations m T it).2.2.2

end InfinitaryCombinatorics.Formalizations.CHBracket
