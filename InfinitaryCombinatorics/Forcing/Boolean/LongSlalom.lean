import InfinitaryCombinatorics.Forcing.Boolean.LongValues
import InfinitaryCombinatorics.Forcing.Boolean.SlalomMinima

/-! Recover the growing width itself and both localization minima in
the supplied long limit. No restriction to the successor width. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Exceeds_d / exceeds_m (w h m n) in M using I :=
  ⟪∃ k ∈ w, Formula.satisfies_orderedPairMem_iff(n,k,h) ∧ m ∈ k⟫

set_predicate Growth_d / growth_m (w h m) in M using I :=
  ⟪∃ k ∈ w, ∀ n ∈ w, ¬ n ∈ k → exceeds_sat_l(w,h,m,n)⟫

set_predicate LongSlalom_d / longSlalom_m () bound in M using I :=
  ⟪∃ w k c P h, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ k ∈ c ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    boundAt_sat_l(w,c) ∧ domAt_sat_l(w,c) ∧ Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧
    (∀ m ∈ w, growth_sat_l(w,h,m)) ∧ locBound_sat_l(w,h,c) ∧ locDom_sat_l(w,h,c)⟫
end

def longSlalom : Sentence := ⟨longSlalom_m,longSlalom_m_freeClosed⟩

theorem Point.growth (U : Point B) {h : ℕ → ℕ} (grow : Localizer.Grows h) :
    ∀ m, U.model.mem m (U.proj naturals) →
      Growth_d U.pairs (U.proj naturals) (U.proj (width h)) m := by
  let p (x : Name B) := value ((args (width h) x).push naturals)
    (growth_m (.bound 0) (.bound 1) (.bound 2))
  let R := fun (V : Point B) => Growth_d V.pairs (V.proj naturals) (V.proj (width h))
  have read (x : Name B) : Reads (p x) (fun V => R V (V.proj x)) := by
    intro V
    unfold p
    rw [← V.truth,growth_sat_l V.pairs]
    rfl
  apply (Reads.allOf num (p := p) (R := R) read U).mp
  refine U.mono U.top (le_iInf fun m => le_of_points fun V _ => (read _ V).mpr ?_)
  obtain ⟨k,hk⟩ := grow m
  refine ⟨_,V.num_mem k,?_⟩
  let q (x : Name B) := value (((args (num m) x).push (width h)).push naturals)
    (exceeds_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  let S := fun (W : Point B) => Exceeds_d W.pairs (W.proj naturals) (W.proj (width h)) (W.proj (num m))
  have r (x : Name B) : Reads (q x) (fun W => S W (W.proj x)) := by
    intro W
    unfold q
    rw [← W.truth,exceeds_sat_l W.pairs]
    rfl
  apply (Reads.allOf num (p := fun x => (Name.mem x (num k))ᶜ ⇨ q x)
    (R := fun W x => ¬ W.model.mem x (W.proj (num k)) → S W x)
    (fun x => (Reads.mem x _).neg.imp (r x)) V).mp
  refine V.mono V.top (le_iInf fun n => le_of_points fun W _ => ?_)
  rw [W.imp,W.compl,← W.mem,W.mem_num,r]
  exact fun hn => ⟨_,W.num_mem _,W.width_entry h n,W.lt_num (hk n (le_of_not_gt hn))⟩

open LongLimit
variable {I : Type} [LinearOrder I] {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
  (h : LongLimit e) (reg : Order.cof I = #I)
  (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠)
  (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (regular : (#I).IsRegular) (big : ℵ₁ < #I)
include h reg proper size ch regular big

theorem long_slalom_top {w : ℕ → ℕ} (grow : Localizer.Grows w) (step : LocalizerSteps e w) :
    sentence B longSlalom = ⊤ := by
  have cont := h.localizer_continuum reg proper size ch regular grow step
  have vals := h.localizer grow step
  rw [reg] at vals
  obtain ⟨v,b,d⟩ := vals
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (longSlalom_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,X,_,U.omega_name,U.first_of_no_enum cont.1,U.ord_mem (ord_lt_ord.mpr big),hp,
      U.long_continuum (aleph0_lt_aleph_one.trans big) cont hp,U.bound_at b,U.dom_at d,
      U.graph_function (check_partition _),U.growth grow,U.caught_at v⟩

theorem long_slalom_consistent [Nontrivial B] {w : ℕ → ℕ}
    (grow : Localizer.Grows w) (step : LocalizerSteps e w) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert longSlalom ZFC) :=
  zfc_consistent_insert ((long_slalom_top h reg proper size ch regular big grow step).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
