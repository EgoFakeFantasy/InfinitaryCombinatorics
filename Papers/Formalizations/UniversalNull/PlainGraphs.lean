import Formalizations.UniversalNull.TrivialSeparation

/-! In the two-element quotient a family indexed in Type 0 has its
ordinary range. This also builds exact graphs for arbitrary small lists
of pairs of internal objects, without a definability hypothesis. -/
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

variable (U : Viewer Prop) {J : Type}

theorem Viewer.holds_prop (p : Prop) : U.holds p ↔ p := by
  by_cases h : p
  · rw [show p = ⊤ from propext (iff_true_intro h)]
    exact ⟨fun _ => trivial,fun _ => U.top⟩
  rw [show p = ⊥ from propext (iff_false_intro h)]
  exact ⟨U.bot,False.elim⟩

theorem Viewer.small_packet (f : J → Name Prop) (a : U.model.Domain) :
    U.model.mem a (U.proj (packet f)) ↔ ∃ i, a = U.proj (f i) := by
  obtain ⟨x,rfl⟩ := U.onto a
  constructor
  · intro h
    rw [U.mem,U.holds_prop,packet,Boolean.mem_family,iSup_Prop_eq] at h
    obtain ⟨i,h⟩ := h
    exact ⟨i.down,(U.eq _ _).mpr ((U.holds_prop _).mpr h)⟩
  rintro ⟨i,h⟩
  rw [h]
  exact packet_in U f i

theorem Viewer.small_range (f : J → U.model.Domain) :
    ∃ Y, ∀ x, U.model.mem x Y ↔ ∃ i, x = f i := by
  choose a e using fun i => U.onto (f i)
  exact ⟨U.proj (packet a),fun x => (U.small_packet a x).trans
    (exists_congr fun i => by rw [e i])⟩

theorem Viewer.small_edges (f g : J → U.model.Domain) :
    ∃ R, ∀ x y, EdgeRel_d U.model R x y ↔ ∃ i, x = f i ∧ y = g i := by
  let K := kpair_interpretation_l U.model U.extensional
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l U.models_zfc)))
  choose p h using fun i => K.total (f i) (g i)
  obtain ⟨R,e⟩ := U.small_range p
  refine ⟨R,fun x y => ?_⟩
  constructor
  · rintro ⟨t,a,b⟩
    obtain ⟨i,rfl⟩ := (e t).mp a
    exact ⟨i,kpair_injective_l _ b (h i)⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨p i,(e _).mpr ⟨i,rfl⟩,h i⟩

theorem Viewer.ordinary_nat {i : U.model.Domain} (h : U.model.mem i (U.proj omegaPacket)) :
    ∃ n : ℕ, i = U.proj (checkNat n) := (U.small_packet checkNat _).mp h

theorem Viewer.ordinary_window {W : U.model.Domain} (h : U.model.mem W (U.proj (clopenName Prop))) :
    ∃ V : Window, W = U.proj (windowName Prop V) :=
  (U.small_packet (windowName Prop) _).mp h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
