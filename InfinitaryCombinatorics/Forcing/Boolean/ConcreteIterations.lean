import InfinitaryCombinatorics.Forcing.Boolean.IterationMinima
import InfinitaryCombinatorics.Forcing.Boolean.IterationMAD
import InfinitaryCombinatorics.Forcing.Boolean.SecondCardinal
import InfinitaryCombinatorics.Forcing.Boolean.IterationBases

/-! Concrete countable-support models in the common sentence language.
The two internal constructions supply the models as well as the CH
grounds. Neither consistency proof takes an external limit as input. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values hiding millerValues millerValues_sat_l

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate FourMinima_d / fourMinima_m (w a) in M using I :=
  ⟪boundAt_sat_l(w,a) ∧ splitAt_sat_l(w,a) ∧ reapingAt_sat_l(w,a) ∧ adAt_sat_l(w,a)⟫

set_predicate MillerTwo_d / millerTwo_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧ fourMinima_sat_l(w,k) ∧
    omegaSplitAt_sat_l(w,k) ∧ ultraAt_sat_l(w,k)⟫

set_predicate MathiasTwo_d / mathiasTwo_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧ fourMinima_sat_l(w,c) ∧
    omegaSplitAt_sat_l(w,c) ∧ ultraAt_sat_l(w,c)⟫

end

def millerTwo : Sentence := ⟨millerTwo_m,millerTwo_m_freeClosed⟩
def mathiasTwo : Sentence := ⟨mathiasTwo_m,mathiasTwo_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c a P : M.Domain}
local_alias "pairs" => pairing Z

theoremₛ read_cardinals (base : BaseValues_d pairs w k c P) :
    FirstUncountable_d pairs w k ∧ NextCard_d pairs k c := by
  obtain_dep ⟨hw,one,two,_,_⟩ := base
  change M.IsHartogsNumber pairs k w at one
  change M.IsHartogsNumber pairs c k at two
  have zf := ZFC.models_zf_l Z
  have first : FirstUncountable_d pairs w k :=
    ⟨one.isCardinal zf pairs,one.not_cardinalLessOrEqual (ZF.modelsKP zf),
      fun i hi => (one.2 i (one.1.mem hi)).mp hi⟩
  have lt := (successor_facts Z hw one two).2.1
  exact ⟨first,two.isCardinal zf pairs,lt,fun i hi => (two.2 i (two.1.mem hi)).mp hi⟩

theoremₛ read_base (base : BaseValues_d pairs w k c P) (d : DomLeast_d pairs w c) :
    LongDom_d pairs w k c P ∧ NextCard_d pairs k c := by
  obtain ⟨first,next⟩ := read_cardinals Z base
  exact ⟨⟨base.1,first,next.2.1,base.2.2.2.1,base.2.2.2.2,dom_at Z base.1 d⟩,next⟩

theoremₛ read_four (hw : M.IsOmega w) (b : UnbLeast_d pairs w a)
    (s : SplitLeast_d pairs w a) (r : ReapLeast_d pairs w a) (ad : MadLeast_d pairs w a) :
    FourMinima_d pairs w a :=
  ⟨bound_at Z hw b,split_at Z hw s,reaping_at Z hw r,mad_at Z hw ad⟩

/-- Keep the original theory and both readings on one structure. -/
theoremₛ extend {old full row : Sentence} (h : M.Models (withSentence old))
    (transfer : ∀ _z : M.Models ZFC, ∀ η : Env M 0, Formula.satisfies η old.formula →
      Formula.satisfies η full.formula ∧ Formula.satisfies η row.formula) :
    M.Models (YesMetaZFC.SetTheory.Theory.insert full
      (YesMetaZFC.SetTheory.Theory.insert row (withSentence old))) := by
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
  have sat := h.2 old (.inr rfl)
  rw [Structure.satisfiesSentence_iff] at sat
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with rfl | rfl | prev
  · rw [Structure.satisfiesSentence_iff]
    exact fun f => (transfer z ⟨Fin.elim0,f⟩ (sat f)).1
  · rw [Structure.satisfiesSentence_iff]
    exact fun f => (transfer z ⟨Fin.elim0,f⟩ (sat f)).2
  exact h.2 _ prev

theoremₛ miller_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η millerJoint.formula) :
    Formula.satisfies η millerTwo.formula ∧ Formula.satisfies η millerValues.formula := by
  obtain_dep ⟨w,k,c,P,base,b,s,d,r,ad,old,_⟩ := (millerJoint_sat_l (pairing z) z.1 η).mp sat
  obtain ⟨hd,next⟩ := Iteration.read_base z base d
  have four := Iteration.read_four z base.1 b s r ad
  obtain_dep ⟨Y,cap,split⟩ := old.2
  exact ⟨(millerTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,four,
      Iteration.omega_at z base.1 four.2.1 cap split,Iteration.ultra_at z base.1 four.2.2.1
        (Iteration.small_ultra z base.1 old)⟩,
    (millerValues_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd⟩⟩

theoremₛ mathias_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η mathiasMad.formula) :
    Formula.satisfies η mathiasTwo.formula ∧ Formula.satisfies η mathiasValues.formula := by
  obtain_dep ⟨w,k,c,P,base,b,s,d,r,ad⟩ := (mathiasMad_sat_l (pairing z) z.1 η).mp sat
  obtain ⟨hd,next⟩ := Iteration.read_base z base d
  have four := Iteration.read_four z base.1 b s r ad
  obtain_dep ⟨i,hi⟩ := base.2.2.2.2.2.symm (ZFC.models_zf_l z) (pairing z)
  have rows := omega_split_power z base.1 base.2.2.2.1
  exact ⟨(mathiasTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,four,
      Iteration.omega_at z base.1 four.2.1 (A := P) ⟨i,hi.1⟩ rows,
      Iteration.ultra_at z base.1 four.2.2.1 (Iteration.power_ultra z base.1 base.2.2.2.1 base.2.2.2.2)⟩,
    (mathiasValues_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,four.1,four.2.1⟩⟩

end Iteration

/-- The countable-support Miller model has 𝔟 = 𝔰 = 𝔯 = 𝔞 = 𝔰ω = 𝔲 = ℵ₁
and 𝔡 = 𝔠 = ℵ₂. The full diagonal MAD assertion remains available. -/
theorem miller_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert millerTwo
      (YesMetaZFC.SetTheory.Theory.insert millerValues (withSentence millerJoint))) := by
  obtain ⟨M,h⟩ := miller_joint_model
  exact ⟨M,Iteration.extend h Iteration.miller_read⟩

/-- Mathias gives the same second successor with all seven minima there. -/
theorem mathias_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert mathiasTwo
      (YesMetaZFC.SetTheory.Theory.insert mathiasValues (withSentence mathiasMad))) := by
  obtain ⟨M,h⟩ := mathias_mad_model
  exact ⟨M,Iteration.extend h Iteration.mathias_read⟩

theorem Iteration.both_consistent {M : Structure.{1}} {a b t : Sentence}
    (h : M.Models (YesMetaZFC.SetTheory.Theory.insert a
      (YesMetaZFC.SetTheory.Theory.insert b (withSentence t)))) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert a ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert b ZFC) := by
  constructor
  · apply FirstOrderSemantics.consistent_l (M := M)
    refine ⟨h.1,fun s hs => h.2 s ?_⟩
    exact hs.imp_right fun z => .inr (.inl z)
  apply FirstOrderSemantics.consistent_l (M := M)
  refine ⟨h.1,fun s hs => h.2 s (.inr ?_)⟩
  exact hs.imp_right fun z => .inl z

theorem miller_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert millerTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert millerValues ZFC) := by
  obtain ⟨_,h⟩ := miller_model
  exact Iteration.both_consistent h

theorem mathias_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert mathiasTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert mathiasValues ZFC) := by
  obtain ⟨_,h⟩ := mathias_model
  exact Iteration.both_consistent h

end InfinitaryCombinatorics.Forcing.Boolean
