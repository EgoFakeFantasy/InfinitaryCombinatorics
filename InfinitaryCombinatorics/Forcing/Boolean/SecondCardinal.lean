import InfinitaryCombinatorics.Forcing.Boolean.OmegaSplit
import InfinitaryCombinatorics.Forcing.Boolean.LongSlalom
import InfinitaryCombinatorics.Forcing.Boolean.LongSuccessors
import InfinitaryCombinatorics.Forcing.AlephTwoValues

/-! For the specific successor length, account for all intermediate
ordinals, including mixtures. The checked length is initial by the
continuum calculation in each application. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal StemIteration

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate NextCard_d / nextCard_m (k c) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧ k ∈ c ∧
    ∀ a ∈ c, Formula.satisfies_cardinalLessOrEqual_iff(a,k)⟫

set_predicate EDTwo_d / edTwo_m () bound in M using I :=
  ⟪∃ w k c P h, stemBase_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k) ∧ adAt_sat_l(w,k) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ successorWidth_sat_l(w,h) ∧
    (diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,c)) ∧ antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate LaverTwo_d / laverTwo_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧ boundAt_sat_l(w,c)⟫

set_predicate LocalizerTwo_d / localizerTwo_m () bound in M using I :=
  ⟪∃ w k c P h, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧ boundAt_sat_l(w,c) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ (∀ m ∈ w, growth_sat_l(w,h,m)) ∧
    locBound_sat_l(w,h,c) ∧ locDom_sat_l(w,h,c)⟫
end

def edTwo : Sentence := ⟨edTwo_m,edTwo_m_freeClosed⟩
def laverTwo : Sentence := ⟨laverTwo_m,laverTwo_m_freeClosed⟩
def localizerTwo : Sentence := ⟨localizerTwo_m,localizerTwo_m_freeClosed⟩

theorem Point.next_card (U : Point B) {κ : Cardinal}
    (initial : U.model.IsCardinal U.pairs (U.proj (ordName (Order.succ κ).ord))) :
    NextCard_d U.pairs (U.proj (ordName κ.ord)) (U.proj (ordName (Order.succ κ).ord)) := by
  refine ⟨initial,U.ord_mem (ord_lt_ord.mpr (Order.lt_succ _)),?_⟩
  apply U.all_smaller (p := fun a => value (args a (ordName κ.ord))
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)))
    (R := fun V a => V.model.CardinalLessOrEqual V.pairs a (V.proj (ordName κ.ord)))
  · intro a V
    rw [← V.truth,Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
    rfl
  · exact fun V _ g small => V.family_le g (Order.lt_succ_iff.mp small)

theorem ed_two_consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert edTwo ZFC) := by
  obtain ⟨_,_,_,_,C,kept,c,b,s,os,v,d,a⟩ := ed_aleph_two_mad ch
  have top : sentence C.Algebra edTwo = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP⟩ := stem_base C (Order.lt_succ _) (by rw [← ch]; exact next_continuum) c v U
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (edTwo_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,_,hP,U.next_card hP.2.2.2.1.1,U.bound_at b,U.split_at s,U.omega_split_at os,
        U.ad_at kept.2.2,U.ultra_at v.2.2.1,U.indep_at (aleph0_lt_aleph_one.trans (Order.lt_succ _))
          v.2.1 v.2.2.2,U.successor_width,U.difference_at d,U.avoided_at (a _ successor_positive)⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

open Set
variable {Q : Type} [Preorder Q] {P : (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType → Type} [∀ i, Preorder (P i)]
  {π : ∀ i, Q → P i} {ρ : ∀ i j, i < j → P j → P i}

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proj : ∀ i, IsProjection (π i)) (cut : ∀ i j l, IsProjection (ρ i j l))
    (comm : ∀ i j l q, ρ i j l (π j q) = π i q)
    (size : ∀ i, #(P i) ≤ 𝔠)
    (last : ∀ p : Q, ∃ s : Set (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType, s.Countable ∧
      ∀ i, (∀ j ∈ s, j < i) → ∀ q, π i q ≤ π i p → q ≤ p)
    (early : ∀ i, ∀ p : P i, ∃ s : Set (Iio i), s.Countable ∧
      ∀ j : Iio i, (∀ k ∈ s, k < j) → ∀ q,
        ρ j.val i j.property q ≤ ρ j.val i j.property p → q ≤ p)

include ch proj cut comm size last early

theorem laver_two_consistent [Nonempty Q] (proper : ∀ i, ProperOnClub (P i))
    (next : ∀ i, ∃ τ : Q → RelativeLaver.Stage (P i),
      IsProjection τ ∧ ∀ q, (τ q).base = π i q) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert laverTwo ZFC) := by
  obtain ⟨b,d,cont⟩ := LongLimit.laver_two ch proj cut comm size last early proper next
  have top : sentence (Completion Q) laverTwo = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨X,hX⟩ := U.long_dom (Order.lt_succ _) d cont
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (laverTwo_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,X,hX,U.next_card hX.2.2.2.2.1.1,U.bound_at b⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem localizer_two_consistent [Nonempty Q] (cc : ∀ i, CCC (P i)) {w : ℕ → ℕ}
    (grow : Localizer.Grows w) (next : ∀ i, ∃ τ : Q → RelativeLocalizer.Stage (P i) w,
      IsProjection τ ∧ ∀ q, (τ q).base = π i q) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert localizerTwo ZFC) := by
  obtain ⟨loc,b,d,cont⟩ := LongLimit.localizer_two ch proj cut comm size last early cc grow next
  have top : sentence (Completion Q) localizerTwo = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨X,hX⟩ := U.long_dom (Order.lt_succ _) d cont
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (localizerTwo_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,X,_,hX,U.next_card hX.2.2.2.2.1.1,U.bound_at b,U.graph_function (check_partition _),
        U.growth grow,U.caught_at loc⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
