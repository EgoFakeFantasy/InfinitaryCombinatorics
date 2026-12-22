import Formalizations.UniversalNull.Forcing
import YesMetaZFC.SetTheory.InnerModel.GCH
import YesMetaZFC.SetTheory.Card.PowerFunction

/-! The GCH ground used before any of the forcings. The three cardinal
successors and all exponentiation bounds are computed in that ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Ground
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Level_d / level_m (a b) in M using I :=
  ⟪Formula.satisfies_isCardinalSuccessor_iff(b,a) ∧
    (∃ P f, Formula.satisfies_isPowerSet_iff(P,a) ∧ Formula.satisfies_isBijectionFromTo_iff(f,P,b)) ∧
    ∀ D F, Formula.satisfies_cardinalLessOrEqual_iff(D,a) →
      Formula.satisfies_isFunctionSpace_iff(F,D,b) → Formula.satisfies_cardinalLessOrEqual_iff(F,b)⟫

set_predicate Start_d / start_m () bound in M using I :=
  ⟪∃ w a k c, Formula.satisfies_isOmega_iff(w) ∧ Level_d(w,a) ∧ Level_d(a,k) ∧ Level_d(k,c)⟫
end

theoremₛ next_level (hg : GCH_d pairs) {w a} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal pairs w a) : ∃ b, Level_d pairs a b ∧
      M.IsInfiniteCardinal pairs w b := by
  obtain_dep ⟨P,b,f,power,hb,bij⟩ := ZF.gch_power_l pairs zf hg hw inf
  have ab := (hb.2 a inf.1.1).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  have bc := hb.isCardinal zf pairs
  have succ : M.IsCardinalSuccessor pairs b a := by
    refine ⟨bc,ab,?_⟩
    intro t ht at'
    rcases KP.ordinal_trichotomy_l kp hb.1 ht.1 with eq | bt | tb
    · exact .inl eq
    · exact .inr bt
    exact (ZF.cardinal_not_le_member_l pairs zf ht at' ((hb.2 t ht.1).mp tb)).elim
  refine ⟨b,⟨succ,⟨P,f,power,bij⟩,?_⟩,bc,CantorMass.trans Z inf.2
    (CantorMass.inc Z (bc.1.transitive.memberSubset ab))⟩
  intro D F small space
  obtainₛ E,fs := ⟪D ⟶ P⟫ using pairs
  have ep := ZF.power_function_bound_l pairs zf hw inf small power fs
  have equiv : M.Equinumerous pairs P b := ⟨f,bij⟩
  obtain_dep ⟨j,e⟩ := ZF.equinumerous_functionSpace zf pairs space fs
    (Structure.Equinumerous.refl zf pairs D) (equiv.symm zf pairs)
  exact CantorMass.trans Z ⟨j,e.1⟩ (CantorMass.trans Z ep ⟨f,bij.1⟩)

theoremₛ start_in_model (hg : GCH_d pairs) : Start_d pairs := by
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega zf
  obtain_dep ⟨a,sa,ia⟩ := next_level Z hg hw (a := w)
    ⟨ZF.omega_cardinal_l pairs zf hw,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  obtain_dep ⟨k,sk,ik⟩ := next_level Z hg hw ia
  obtain_dep ⟨c,sc,_⟩ := next_level Z hg hw ik
  exact ⟨w,a,k,c,hw,sa,sk,sc⟩

def start : Sentence := ⟨start_m,start_m_freeClosed⟩

theoremₛ derives_start : Derives (ZFC_GCH kpair_convention_l) start := by
  have ext : Derives (ZFC_GCH kpair_convention_l) Axioms.extensionality := by
    have ax : fo_theory (ZFC_GCH kpair_convention_l) (fo_sentence Axioms.extensionality) :=
      ⟨_,.inl (.zf .extensionality),rfl⟩
    unfold YesMetaZFC.SetTheory.Definitional.Project.Derives
    simpa [Logic.FirstOrder.Formula.fromSentence,Logic.FirstOrder.Renaming.emptyFree] using
      (Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) ax)
  apply FirstOrderSemantics.complete_l ext
  intro N h
  have z : N.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
  have g := h.2 (gch_sentence_l kpair_convention_l) (.inr rfl)
  rw [Structure.satisfiesSentence_iff] at g ⊢
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (start_sat_l I z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (start_in_model z ((gch_sat_l I z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mp (g f)))

/-- Use the constructible universe of a Henkin model. We need neither
external well-foundedness nor a transitive set model. -/
theoremₛ countable_ground (h : Consistent ZFC) :
    ∃ G : Structure.{0}, G.Models (ZFC_GCH kpair_convention_l) ∧
      G.SatisfiesSentence start ∧ ∃ e : Nat → G.Domain, Function.Surjective e := by
  have eq : Values.withSentence Axioms.extensionality = ZFC := by
    funext s
    apply propext
    exact ⟨fun hs => hs.elim id (fun e =>
      e.symm ▸ (show ZFC Axioms.extensionality from .zf .extensionality)),Or.inl⟩
  obtain_dep ⟨N,n,_⟩ := DiagramCodes.ground_of_consistency
    (σ := Axioms.extensionality) (eq.symm ▸ h)
  rw [eq] at n
  have hc := FirstOrderSemantics.consistent_l
    (InnerModel.l_model_gch_l (ZFC.models_zf_l n))
  obtain_dep ⟨G,g,e,onto⟩ := DiagramCodes.ground_of_consistency
    (σ := gch_sentence_l kpair_convention_l) hc
  exact ⟨G,g,FirstOrderSemantics.sound_l g derives_start,e,onto⟩


/-- It suffices to carry out the construction over GCH. The premise
is still a derivation of a nonempty order forcing the joint tests. -/
theoremₛ relative_over_gch (build : Derives (ZFC_GCH kpair_convention_l) witness)
    (h : Consistent ZFC) : Consistent (Values.withSentence separation) := by
  obtain_dep ⟨G,g,_,enum,onto⟩ := countable_ground h
  have z : G.Models ZFC := ⟨g.1,fun s hs => g.2 s (.inl hs)⟩
  exact realize_order z enum onto (FirstOrderSemantics.sound_l g build)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Ground
