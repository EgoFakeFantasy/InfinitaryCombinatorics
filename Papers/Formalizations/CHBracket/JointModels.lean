import Formalizations.CHBracket.PairIteration
import Formalizations.CHBracket.ExactCounterexample
import Formalizations.CHBracket.GraphMeasure

/-!
# Joint theories at a fixed value of the continuum

Haoxuan Ye

The two theories use actual functions on unordered pairs. In the negative case
all conclusions hold in every Boolean quotient of any presentation, with a
quotient through each nonzero condition. The starting universe in `answer` is
the full graph universe of small sets in the Lean metatheory.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Constructible.Universe

/-- Both backgrounds are fixed in both models. -/
abbrev common : YesMetaZFC.SetTheory.Theory :=
  add continuumTwo (ZFC_not_CH kpair_convention_l)

abbrev positive : YesMetaZFC.SetTheory.Theory :=
  add Unordered.question (add Unordered.strong common)

abbrev negative : YesMetaZFC.SetTheory.Theory :=
  add (negate Unordered.question) (add Unordered.missingClass
    (add Unordered.binary (add Unordered.finite (add (negate Unordered.strong) common))))

theorem positive_model_exists :
    ∃ M : Structure.{1}, M.Models positive ∧ M.SatisfiesSentence Unordered.strong := by
  obtain ⟨M,s,r⟩ := yes_model
  have y := (Unordered.strong_at (ZFC.models_zf_l s.zfc)).mpr r
  have q : M.SatisfiesSentence Unordered.question := (implication_at _ _).mpr fun _ => y
  exact ⟨M,insert_model (insert_model (insert_model s.native s.cont) y) q,y⟩

variable {κ : Cardinal.{0}} {A : Type} [CompleteBooleanAlgebra A]

theorem every_point (h : IterationConclusion κ A) (U : Point A) :
    U.model.Models negative ∧ ¬ U.model.SatisfiesSentence Unordered.strong := by
  have z := ZFC.models_zf_l U.models_zfc
  obtain ⟨w,P,bg,thin,_⟩ :=
    (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mp (U.mono U.top h.2.1.symm.le)
  have s := setting U.pairs U.models_zfc ⟨w,_,_,P,bg⟩
  have f := (Unordered.finite_at z).mpr ((at_env _ (U.proj naturals)).mpr
    ((finiteTheorem_sat_l U.pairs U.extensional _).mpr
      ⟨w,_,_,bg.1,bg.2.1,bg.2.2.1,thin⟩))
  have g := Unordered.misses_at z f
  have p := (Unordered.binary_at z).mpr ((binary_at s.zfc).mpr s.larger)
  have n := Unordered.excludes_spectrum z g
  have q : ¬ U.model.SatisfiesSentence Unordered.question :=
    fun r => n ((implication_at _ _).mp r ((native_notCH_at z).mp s.larger))
  have neg := (neg_iff U.model.nonempty.some _).mpr n
  have nq := (neg_iff U.model.nonempty.some _).mpr q
  exact ⟨insert_model (insert_model (insert_model (insert_model
    (insert_model (insert_model s.native s.cont) neg) f) p) g) nq,n⟩

/-- All sentences of the same theory have Boolean value one. -/
theorem forced (h : IterationConclusion κ A) :
    (∀ t, negative t → sentence A t = ⊤) ∧
      ∀ b : A, b ≠ ⊥ → ∃ U : Point A, U.holds b ∧ U.model.Models negative := by
  constructor
  · intro t ht
    exact top_unique (le_of_points fun U _ =>
      (U.sentence_iff t).mp ((every_point h U).1.2 _ ht))
  intro b nz
  obtain ⟨U,u⟩ := Point.exists_point nz
  exact ⟨U,u,(every_point h U).1⟩

/-- The same two models witness both separations. -/
theorem separate (h : IterationConclusion κ A) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  let := h.1
  obtain ⟨U,_⟩ := Point.exists_point (top_ne_bot : (⊤ : A) ≠ ⊥)
  obtain ⟨M,m,y⟩ := positive_model_exists
  obtain ⟨n,no⟩ := every_point h U
  have mp : M.Models common := ⟨m.1,fun t ht => m.2 t (.inr (.inr ht))⟩
  have np : U.model.Models common :=
    ⟨n.1,fun t ht => n.2 t (.inr (.inr (.inr (.inr (.inr ht)))))⟩
  have mz : M.Models ZFC := ⟨mp.1,fun t ht => mp.2 t (.inr (.inl ht))⟩
  have nz : U.model.Models ZFC := ⟨np.1,fun t ht => np.2 t (.inr (.inl ht))⟩
  exact ⟨FirstOrderSemantics.consistent_l m,FirstOrderSemantics.consistent_l n,
    split_of_models mp np y no,split_of_models mz nz (m.2 _ (.inl rfl))
      ((neg_iff U.model.nonempty.some _).mp (n.2 _ (.inl rfl)))⟩

theorem all_presentations [OrderBot (Stage κ)] (m : MeasureAt κ)
    (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧
      Unordered.atPairs (A := T.BA ⊤) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ ∧
      (∀ t, negative t → sentence (T.BA ⊤) t = ⊤) ∧
      ∀ b : T.BA ⊤, b ≠ ⊥ → ∃ U : Point (T.BA ⊤), U.holds b ∧ U.model.Models negative := by
  have h := iteration_result m T it
  exact ⟨h.1,Unordered.holds h,forced h⟩

theorem measurable (h : IsMeasurable κ) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  obtain ⟨m⟩ := h
  let _ : OrderBot (Stage κ) := by
    have small : Nonempty (Stage κ) := mk_ne_zero_iff.mp
      ((mk_ord_toType κ).trans_ne (ne_of_gt (aleph0_pos.trans m.unc)))
    have s := Set.univ_nonempty (α := Stage κ)
    exact { bot := wellFounded_lt.min _ s, bot_le := fun a =>
      le_of_not_gt (wellFounded_lt.not_lt_min _ (Set.mem_univ a)) }
  obtain ⟨_,_,h⟩ := iteration_exists m
  exact separate h

theorem answer (meas : V.{0}.SatisfiesSentence Native.hasMeasure) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  obtain ⟨_,h⟩ := Native.measure_sentence.mp meas
  exact measurable h

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
