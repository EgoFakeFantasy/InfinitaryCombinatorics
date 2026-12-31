import Formalizations.UniversalNull.GuardLists
import Formalizations.UniversalNull.HighCardinal

/-! Three layers of pair lists give an upper bound for the continuum.
Each layer is interpreted internally, including mixed labels. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

section
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)
set_predicate HeightWindow_d / heightWindow_m () bound in M using J :=
  ⟪∃ w P I K T R S U, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    LabelRows_d(w,I,R) ∧ LabelRows_d(I,K,S) ∧ LabelRows_d(K,T,U) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(P,T)⟫
end

def heightWindow : Sentence := ⟨heightWindow_m,heightWindow_m_freeClosed⟩

theorem tags_over_guards (h : #CoverIndex ≤ #GuardIndex) :
    ∃ f : TagIndex → GuardIndex → TagIndex, PairLists f := by
  obtain ⟨e⟩ := (show Nonempty (CoverIndex ↪ GuardIndex) from h)
  obtain ⟨g,p⟩ := tag_lists
  refine ⟨fun t => Function.extend e (g t) (fun _ => t),fun x y => ?_⟩
  obtain ⟨i,a⟩ := p x y
  exact ⟨e i,by simpa only [e.injective.extend_apply] using a⟩

theorem height_window_of {J : Type} {B : Type} [CompleteBooleanAlgebra B]
    (index : IndexedSeparation B (Set ℕ))
    (first : ∀ U : Viewer B, ∃ R,
      LabelRows_d U.model (U.proj omegaPacket) (U.proj (labelsName B (Set ℕ))) R)
    (second : ∀ U : Viewer B, ∃ R,
      LabelRows_d U.model (U.proj (labelsName B (Set ℕ))) (U.proj (labelsName B J)) R)
    (tags : ∃ g : TagIndex → J → TagIndex, PairLists g)
    (all : ReadsEveryReal B TagIndex) :
    Boolean.sentence B heightWindow = ⊤ := by
  obtain ⟨b,t⟩ := tags
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨R,r⟩ := first U
  obtain ⟨S,s⟩ := second U
  obtain ⟨_,w⟩ := index.witness U
  exact (heightWindow_sat_l (Viewer.modelPair U) U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,w.1.1,w.1.2.1,r,s,Viewer.pair_table U t,all.internal U⟩

theorem set_height_window (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (h : #CoverIndex ≤ #GuardIndex) :
    Boolean.sentence SetAlgebra heightWindow = ⊤ := by
  obtain ⟨g,s⟩ := guard_lists
  obtain ⟨a,r⟩ := countable_rows (J := Set ℕ) (by rw [mk_set_nat,ch])
  exact height_window_of (J := GuardIndex) set_indexed (fun U => ⟨_,Viewer.label_rows U r⟩)
    (fun U => ⟨_,Viewer.pair_table U s⟩) (tags_over_guards h) set_reads_all

theorem StandardWorld.step_size (V : StandardWorld.{u}) {I J R κ δ}
    (r : LabelRows_d V.model I J R) (a : V.atMost I κ)
    (u : V.atMost V.w κ) (t : V.model.IsHartogsNumber V.pairing δ κ) :
    V.atMost J δ :=
  r.bound_infinite V.zfc V.windows.1
    (t.isCardinal (ZFC.models_zf_l V.zfc) V.pairing)
    (fun b => t.not_cardinalLessOrEqual V.kp (CantorMass.trans V.zfc b a))
    (CantorMass.trans V.zfc a (V.into_hartogs t)) (CantorMass.trans V.zfc u (V.into_hartogs t))

theorem StandardWorld.height_bound (V : StandardWorld.{u})
    (h : V.model.SatisfiesSentence heightWindow) {κ δ η}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ)
    (three : V.model.IsHartogsNumber V.pairing η δ) :
    V.atMost V.P η := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,I,K,T,R,S,U,om,p,r,s,t,g⟩ :=
    (heightWindow_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega om
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (p i).trans (V.windows.2.1 i).symm
  subst P
  have a := V.step_size s (r.bound V.zfc V.windows.1 one) (V.into_hartogs one) two
  have b := V.step_size t a (CantorMass.trans V.zfc (V.into_hartogs one)
    (V.into_hartogs two)) three
  exact CantorMass.trans V.zfc g b

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
