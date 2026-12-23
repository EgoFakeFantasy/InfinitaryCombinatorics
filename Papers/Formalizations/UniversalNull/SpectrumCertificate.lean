import Formalizations.UniversalNull.SpectrumProduct
import Formalizations.UniversalNull.WitnessReduction

/-! # State and transfer a single first-order forcing witness -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct

open scoped InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.CountableSupport

/-! One ground sentence, with the order and a positive element
bound only once. Its four forcing predicates refer to this same order.
We verify the sentence both before and after reflection. -/
section
section
variable {M : Structure.{u}} (hE : Extensional M)
variable (a b c d : Sentence)
@[local simp] private theorem spectrum_closed (s : Sentence) : s.formula.FreeClosed := s.freeClosed

set_predicate SpectrumWitness_d / spectrumWitness_m () bound in M using hE :=
  ⟪∃ D R z p, cond_order_sat_l(D,R,z) ∧ p ∈ D ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧
    force_all_anchor_sat_l[⟨a.formula,a.freeClosed⟩] (rowₛ[],D,R,z) ∧
    force_all_anchor_sat_l[⟨b.formula,b.freeClosed⟩] (rowₛ[],D,R,z) ∧
    force_all_anchor_sat_l[⟨c.formula,c.freeClosed⟩] (rowₛ[],D,R,z) ∧
    force_all_anchor_sat_l[⟨d.formula,d.freeClosed⟩] (rowₛ[],D,R,z)⟫
end

def spectrumAnchor : Sentence :=
  ⟨spectrumWitness_m projectGap minimumSpectrum measureSeparation separation,
    spectrumWitness_m_freeClosed _ _ _ _⟩

theorem ground_spectrum_anchor : sg_structure.{0}.SatisfiesSentence spectrumAnchor := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (spectrumWitness_sat_l sg_extensional projectGap minimumSpectrum
    measureSeparation separation ⟨Fin.elim0,f⟩).mpr
    ⟨groundCarrier SpectrumAlgebra,groundOrder SpectrumAlgebra,groundLabel (⊥ : SpectrumAlgebra),
      groundLabel (⊤ : SpectrumAlgebra),ground_conditions SpectrumAlgebra,groundLabel_in _,
      fun e => spectrum_indexed.proper (groundLabel_injective e),
      all_ground_forces product_project_top _,all_ground_forces product_minimum_top _,
      all_ground_forces product_measure_top _,all_ground_forces product_chart_top _⟩

theorem ReflectedGround.spectrum_anchor (G : ReflectedGround SpectrumAlgebra) :
    G.M.SatisfiesSentence spectrumAnchor := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (spectrumWitness_sat_l G.zfc.1 projectGap minimumSpectrum
    measureSeparation separation ⟨Fin.elim0,f⟩).mpr
    ⟨G.D,G.R,G.z,G.one,G.conditions,G.one_mem,G.one_ne spectrum_indexed.proper,
      G.force_top product_project_top _,G.force_top product_minimum_top _,
      G.force_top product_measure_top _,G.force_top product_chart_top _⟩

end

/-! The ground certificate suffices even when the countable
ground is externally ill-founded. This reduction does not invoke
the separate proof of the certificate in the small-graph model. -/
section
def spectrumGroundTheory := Values.withSentence spectrumAnchor

theorem spectrum_anchor_model {M : Structure.{u}} (Z : M.Models ZFC) (e : ℕ → M.Domain)
    (he : Function.Surjective e) (w : M.SatisfiesSentence spectrumAnchor) :
    ∃ D R z, Cond_order_d M D R z ∧ ∃ U, Generic_d M D R z U ∧
      (extension_l M (ZFC.models_zf_l Z) D R z U).Models spectrumTheory := by
  rw [Structure.satisfiesSentence_iff] at w
  obtain ⟨D,R,z,p,O,m,n,a,b,c,d⟩ :=
    (spectrumWitness_sat_l Z.1 projectGap minimumSpectrum measureSeparation separation
      (Definable.nilEnv (e 0))).mp (w (fun _ => e 0))
  obtain ⟨U,g,hp⟩ := internal_generic_l O e he m n
  have E := preserves_zfc_l O Z g
  refine ⟨D,R,z,O,U,g,E.1,fun s hs => ?_⟩
  rcases hs with rfl | rfl | rfl | rfl | h
  · exact force_closed_at Z O g hp measureSeparation _ (c p m n)
  · exact force_closed_at Z O g hp separation _ (d p m n)
  · exact force_closed_at Z O g hp minimumSpectrum _ (b p m n)
  · exact force_closed_at Z O g hp projectGap _ (a p m n)
  exact E.2 s h

theorem relative_to_spectrum_anchor (h : Consistent spectrumGroundTheory) :
    Consistent spectrumTheory := by
  obtain ⟨M,z,e,he⟩ := DiagramCodes.ground_of_consistency (σ := spectrumAnchor) h
  have Z : M.Models ZFC := ⟨z.1,fun s hs => z.2 s (Or.inl hs)⟩
  obtain ⟨D,R,t,O,U,g,k⟩ := spectrum_anchor_model Z e he (z.2 spectrumAnchor (Or.inr rfl))
  exact FirstOrderSemantics.consistent_l k

theorem spectrum_ground_consistency : Consistent spectrumGroundTheory := by
  have m : sg_structure.{0}.Models spectrumGroundTheory := by
    refine ⟨sg_extensional,fun s hs => ?_⟩
    rcases hs with z | rfl
    · exact sg_project_zfc.2 s z
    exact ground_spectrum_anchor
  exact FirstOrderSemantics.consistent_l m

theorem spectrum_anchor_iff :
    Derives ZFC spectrumAnchor ↔ ∀ M : Structure.{0}, M.Models ZFC →
      ∀ e : ℕ → M.Domain, Function.Surjective e → M.SatisfiesSentence spectrumAnchor := by
  constructor
  · exact fun d _ z _ _ => FirstOrderSemantics.sound_l z d
  intro h
  apply Values.derive_on_countable_grounds
  intro M z e he η
  have a := (Structure.satisfiesSentence_iff _ _).mp (h M z e he) η.free
  exact (Formula.closed_env_l _ spectrumAnchor.freeClosed
    (show (Fin.elim0 : Fin 0 → M.Domain) = η.bound from Subsingleton.elim _ _)).mp a

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
