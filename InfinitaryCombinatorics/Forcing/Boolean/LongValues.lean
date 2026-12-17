import InfinitaryCombinatorics.Forcing.Boolean.Noncollapse
import InfinitaryCombinatorics.Forcing.Boolean.RealCover
import InfinitaryCombinatorics.Forcing.LongLaverLocalizer

/-! The exact long-limit interface. Distinct Baire names are encoded as
subsets of omega and no-collapse is applied to possible enumerations
of that family. Local name covers supply the reverse inequality. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

def digits (v : ℕ → ℕ → B) (n : ℕ) := v n.unpair.1 n.unpair.2

theorem digits_eq_le {v w : ℕ → ℕ → B} (hw : PartitionName w) :
    Name.eqv (real (digits v)) (real (digits w)) ≤ ⨅ n, relationValue (· = ·) (v n) (w n) := by
  refine le_iInf fun n => le_iInf fun a => le_iInf fun b => le_iInf fun ne =>
    le_of_points fun U h => (U.compl _).mpr ?_
  intro ab
  have e := (U.eq _ _).mpr h
  have read (x : ℕ → ℕ → B) :
      U.model.mem (U.proj (num (Nat.pair n a))) (U.proj (real (digits x))) ↔ U.holds (x n a) := by
    rw [U.mem]
    change U.holds (bits (real (digits x)) (Nat.pair n a)) ↔ _
    simp [bits_real,digits]
  rw [U.inf] at ab
  have ha := (read v).mpr ab.1
  rw [e, read w] at ha
  exact U.bot (U.mono ((U.inf _ _).mpr ⟨ha,ab.2⟩) (hw.2 n a b ne).le)

namespace Point
variable (U : Point B) {κ : Cardinal.{0}}

theorem long_continuum (big : ℵ₀ < κ) (h : LongContinuumValue B κ)
    {P} (hp : U.model.IsPowerSetOf P (U.proj naturals)) :
    U.model.IsCardinalOf U.pairs (U.proj (ordName κ.ord)) P := by
  obtain ⟨_,no,⟨v,hv,dis⟩,cover⟩ := h
  let a (i : κ.ord.ToType) := real (digits (v i))
  have inj (V : Point B) : Function.Injective (fun i => V.proj (a i)) := by
    have ne (i j : κ.ord.ToType) (lt : i < j) (eq : V.proj (a j) = V.proj (a i)) : False :=
      V.bot (V.mono ((V.eq _ _).mp eq) ((digits_eq_le (hv i)).trans_eq (dis i j lt)))
    intro i j e
    exact le_antisymm (le_of_not_gt fun l => ne j i l e) (le_of_not_gt fun l => ne i j l e.symm)
  have zf := ZFC.models_zf_l U.models_zfc
  have sub : U.model.MemberSubset (U.proj (family a)) P := by
    have r := Reads.allOf a (p := fun s => ⨅ t, Name.mem t s ⇨ Name.mem t naturals)
      (R := fun V s => V.model.MemberSubset s (V.proj naturals)) (fun s V => (V.subset _ _).symm)
    intro s hs
    exact (hp s).mpr ((r U).mp (U.mono U.top (le_iInf fun i =>
      le_of_points fun V _ => (V.subset _ _).mp (V.real_subset _))) s hs)
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection zf U.pairs sub
  have low : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      ¬ U.model.CardinalLessOrEqual U.pairs (U.proj (family a)) μ := by
    apply U.all_smaller (p := fun x => (value (args (family a) x)
      (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)))ᶜ)
      (R := fun V x => ¬ V.model.CardinalLessOrEqual V.pairs (V.proj (family a)) x)
    · intro x V
      rw [V.compl, ← V.truth, Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
      rfl
    · intro V J g size
      have sz := mk_ord_toType κ
      have : Infinite κ.ord.ToType := aleph0_le_mk_iff.mp (big.trans_eq sz.symm).le
      exact V.no_injection a g inj (no _ _ sz.ge (size.trans_eq sz.symm)) (fun _ e => e)
  have least (μ) (hm : U.model.mem μ (U.proj (ordName κ.ord))) :
      ¬ U.model.CardinalLessOrEqual U.pairs P μ := by
    rintro ⟨f,hf⟩
    exact low μ hm (ZF.exists_compositionInjection zf U.pairs inc hf)
  have le := U.power_le_of_cover hp (κ := κ) cover
  refine ⟨U.initial_of_minimal le least,?_⟩
  by_contra ne
  have strict : U.model.CardinalLess U.pairs P (U.proj (ordName κ.ord)) :=
    ⟨le,fun ⟨_,bij⟩ => ne (ZF.exists_inverseBijection zf U.pairs bij)⟩
  obtain ⟨μ,hm,bound⟩ := ZF.ordinal_small_bound_l U.pairs zf (U.ordinal _) strict
  exact least μ hm bound

end Point

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate LongBD_d / longBD_m () bound in M using I :=
  ⟪∃ w k c P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ k ∈ c ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    boundAt_sat_l(w,c) ∧ domAt_sat_l(w,c)⟫

def longBD : Sentence := ⟨longBD_m,longBD_m_freeClosed⟩

theorem long_top {κ : Cardinal} (big : ℵ₁ < κ) (cont : LongContinuumValue B κ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) κ) :
    sentence B longBD = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (longBD_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,U.omega_name,U.first_of_no_enum cont.1,U.ord_mem (ord_lt_ord.mpr big),hp,
      U.long_continuum (aleph0_lt_aleph_one.trans big) cont hp,U.bound_at b,U.dom_at d⟩

section
open LongLimit
variable {I : Type} [LinearOrder I] {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
  (h : LongLimit e) (reg : Order.cof I = #I)
  (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠)
  (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (regular : (#I).IsRegular) (big : ℵ₁ < #I)
include h reg proper size ch regular big

theorem long_laver (step : LaverSteps e) : sentence B longBD = ⊤ := by
  have bd := h.laver step
  rw [reg] at bd
  exact long_top big (h.laver_continuum reg proper size ch regular step) bd.1 bd.2

theorem long_localizer {w : ℕ → ℕ} (grow : Localizer.Grows w) (step : LocalizerSteps e w) :
    sentence B longBD = ⊤ := by
  have bd := (h.localizer grow step).2
  rw [reg] at bd
  exact long_top big (h.localizer_continuum reg proper size ch regular grow step) bd.1 bd.2

/-- The limit and step embeddings remain explicit inputs to this
consistency result. Either step system suffices. -/
theorem long_consistent [Nontrivial B]
    (steps : LaverSteps e ∨ ∃ w, Localizer.Grows w ∧ LocalizerSteps e w) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert longBD ZFC) := by
  have top : sentence B longBD = ⊤ := by
    rcases steps with laver | ⟨_,grow,loc⟩
    · exact long_laver h reg proper size ch regular big laver
    · exact long_localizer h reg proper size ch regular big grow loc
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end
end InfinitaryCombinatorics.Forcing.Boolean
