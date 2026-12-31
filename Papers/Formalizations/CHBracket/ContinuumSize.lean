import Formalizations.CHBracket.HartogsCH
import Formalizations.CHBracket.LargeHistory

/-!
# Initial ordinals and the size of the reals in a model

The witnesses are sets of the model. The last lemma produces an internal
injection of the second uncountable cardinal into the power set of ω.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

theorem cardinals (zf : M.Models ZF) :
    ∃ w k c, M.IsOmega w ∧ FirstUncountable_d I w k ∧ NextCard_d I k c := by
  obtain ⟨w,hw⟩ := ZF.exists_omega zf
  obtain ⟨k,s,_⟩ := ZF.cardinalSuccessor_existsUnique zf I (hw.isOrdinal (ZF.modelsKP zf))
  obtain ⟨c,t,_⟩ := ZF.cardinalSuccessor_existsUnique zf I s.1.1
  exact ⟨w,k,c,hw,⟨s.1,ZF.cardinal_not_le_member_l I zf s.1 s.2.1,
    fun _ => ZF.cardinal_succ_bound_l I zf s⟩,t.1,t.2.1,fun _ => ZF.cardinal_succ_bound_l I zf t⟩

theorem reals_injection (z : M.Models ZFC) {w k c P} (hw : M.IsOmega w)
    (hk : FirstUncountable_d I w k) (hc : NextCard_d I k c) (hp : M.IsPowerSetOf P w)
    (h : ¬ CH_d I) : M.CardinalLessOrEqual I c P := by
  have zf := ZFC.models_zf_l z
  obtain ⟨d,hd,eq⟩ := ZFC.cardinal_rep_l I z P
  obtain ⟨f,hf⟩ := eq
  have large : ¬ M.mem d c := by
    intro l
    obtain ⟨g,hg⟩ := ZF.exists_inverseBijection zf I hf
    exact h ((native_ch_iff I zf).mpr ⟨w,P,k,hw,hp,
      ZF.hartogs_bound_l I zf hk.1.1 hk.2.2 hk.2.1,
      ErdosRado.compose I zf ⟨g,hg.1⟩ (hc.2.2 _ l)⟩)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) hc.1.1 hd.1 with rfl|l|l
  · exact ⟨f,hf.1⟩
  · exact ErdosRado.compose I zf
      (ZF.exists_inclusionInjection zf I (hd.1.transitive c l)) ⟨f,hf.1⟩
  exact (large l).elim

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
