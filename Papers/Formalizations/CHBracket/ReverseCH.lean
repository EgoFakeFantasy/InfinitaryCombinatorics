import Formalizations.CHBracket.HomogeneousSet
import Formalizations.CHBracket.Consequences

/-!
# The reverse implication in the object theory

Erdős–Rado excludes the strong colouring under CH. The equivalence
uses the same two sentences as the independence theorem, with the
biconditional of the original Project syntax.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

theorem ch_homogeneous {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (z : M.Models ZFC) {w k c R} (hw : M.IsOmega w) (hk : FirstUncountable_d I w k)
    (hc : NextCard_d I k c) (h : CH_d I) (paint : Paint_d I w c R) :
    ∃ A, M.MemberSubset A c ∧ M.Equinumerous I k A ∧ ∃ n, M.mem n w ∧
      ∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y → Edge_d I R x y n := by
  have zf := ZFC.models_zf_l z
  obtain ⟨u,l,P,hu,hl,hp,eq⟩ := h
  obtain rfl := Structure.IsOmega.eq_l zf.1 hu hw
  obtain rfl := first_unique I zf hl hk
  refine ErdosRado.homogeneous I z hw hk hc.1.1 hp (fun large => ?_) paint
  obtain ⟨f,hf⟩ := eq.symm zf I
  exact ZF.cardinal_not_le_member_l I zf hc.1 hc.2.1 (ErdosRado.compose I zf large ⟨f,hf.1⟩)

theorem ch_excludes {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
    (z : M.Models ZFC) (h : CH_d I) : ¬ Strong_d I := by
  rintro ⟨w,k,c,hw,hk,hc,R,paint,all⟩
  obtain ⟨A,sub,eq,n,hn,hom⟩ := ch_homogeneous I z hw hk hc h paint
  obtain ⟨m,s,hm⟩ := hw.1.2 n hn
  obtain ⟨x,hx,y,hy,ne,e⟩ := all A sub eq m hm
  have a := (paint x (sub x hx) y (sub y hy)).2.2 n hn m hm (hom _ hx _ hy ne) e
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) _ (a ▸ s.predecessor_mem)

theorem excludes_at {M : Structure.{1}} (z : M.Models ZFC)
    (p : M.SatisfiesSentence ch) : ¬ M.SatisfiesSentence strong := by
  have m := ZFC.models_zf_l z
  let I := canonical m
  have h := M.nonempty.some
  intro q
  exact ch_excludes I z ((ch_sat_l I m.1 _).mp ((at_env _ h).mp p))
    ((strong_sat_l I m.1 _).mp ((at_env _ h).mp q))

theorem strong_imp_notCH : Derives ZFC (implies strong notCH) := by
  apply LargeModels.complete (.zf .extensionality)
  intro M m
  rw [implication_at,notCH,neg_iff M.nonempty.some]
  exact fun p q => excludes_at m q p

theorem ch_imp_negative : Derives ZFC (implies ch (negate strong)) := by
  apply LargeModels.complete (.zf .extensionality)
  intro M m
  rw [implication_at,neg_iff M.nonempty.some]
  exact excludes_at m

def equivalence : Sentence :=
  ⟨.iff notCH.formula strong.formula,notCH.freeClosed,strong.freeClosed⟩

theorem equivalence_at {M : Structure.{1}} :
    M.SatisfiesSentence equivalence ↔
      (M.SatisfiesSentence notCH ↔ M.SatisfiesSentence strong) := by
  rw [at_env _ M.nonempty.some,at_env notCH M.nonempty.some,at_env strong M.nonempty.some]
  exact Formula.satisfies_iff_iff _ _ _

theorem equivalence_models (neg : ∃ M : Structure.{1}, Setting M ∧ ¬ M.SatisfiesSentence strong) :
    Splits ZFC equivalence := by
  obtain ⟨M,m,yes⟩ := yes_model
  obtain ⟨N,n,no⟩ := neg
  exact split_of_models m.zfc n.zfc (equivalence_at.mpr ⟨fun _ => yes,fun _ => m.larger⟩)
    fun h => no ((equivalence_at.mp h).mp n.larger)

theorem equivalence_splits {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Splits ZFC equivalence := equivalence_models (no_model h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
