import InfinitaryCombinatorics.Constructible.MorassRepresentation
import MorassExistence

/-! # Simplified morasses at arbitrary regular uncountable cardinals in L

Apply the relativized object theorem to native ordinals. The final
corollary also supplies the inner successor when the input is a
regular uncountable mathlib cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β : Ordinal.{u}} {κ : Cardinal.{u}}

/-- The range of a coded cofinal sequence is cofinal on the native ordinal. -/
theorem cof_eq_of_sequence {f : M.Domain}
    (s : M.IsCofinalOrdinalSequence (pairs E.zf) f (E.val α) (E.val β)) :
    β.cof = α.cof := by
  have g := s.isIncreasing.1.1
  have total (x : α.ToType) : ∃ y : β.ToType, Rd_entry_d (E.point x) (E.point y) f := by
    obtain ⟨a,e⟩ := (g.2.2 _).mp (E.point_mem x)
    obtain ⟨y,rfl⟩ := E.points (s.value_mem (E.point_mem x) e)
    exact ⟨y,e⟩
  choose F read using total
  have co : IsCofinal (Set.range F) := by
    intro y
    obtain ⟨_,ran,un⟩ := s.isLimit.2.2
    obtain ⟨a,m,n⟩ := (un _).mp (E.point_mem y)
    obtain ⟨i,e⟩ := (ran _).mp m
    obtain ⟨x,rfl⟩ := E.points ((g.2.2 _).mpr ⟨a,e⟩)
    have eq := g.2.1.2 _ _ _ e (read x)
    exact ⟨F x,⟨x,rfl⟩,(E.point_lt.mp (eq ▸ n)).le⟩
  have mono : StrictMono F := by
    intro x y xy
    exact E.point_lt.mp (s.isIncreasing.2 _ (E.point_mem x) _ (E.point_mem y)
      (E.point_lt.mpr xy) _ _ (read x) (read y))
  rw [← cof_toType,← cof_toType]
  exact (Order.cof_congr_of_strictMono mono co).symm

theorem cof_le_card_of_sequence {f : M.Domain}
    (s : M.IsCofinalOrdinalSequence (pairs E.zf) f (E.val α) (E.val β)) :
    β.cof ≤ α.card :=
  (E.cof_eq_of_sequence s).le.trans (Ordinal.cof_le_card α)

/-- A cofinality computed internally and the original ordinal have
equal native cofinalities, even if internal cardinals have collapsed. -/
theorem cof_eq_of_internal (h : M.IsCofinality (pairs E.zf) (E.val α) (E.val β)) :
    β.cof = α.cof := by
  obtain ⟨_,s⟩ := h.2.1
  exact E.cof_eq_of_sequence s

/-- Regularity descends along an exact coding of the ordinals. -/
theorem regular (reg : κ.IsRegular) :
    M.IsRegularCardinal (pairs E.zf) (E.val κ.ord) := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal E.zf (pairs E.zf) E.omega
    (ZF.omega_cardinal_l (pairs E.zf) E.zf E.omega) (E.infinite reg.aleph0_le)
  refine ⟨E.cardinal κ,lim.hasCofinalOrdinalSequence_self E.zf (pairs E.zf),?_⟩
  rintro a ⟨f,s⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP E.zf) (E.ordinal κ.ord)
    s.isIncreasing.1.1.1 with eq|m|m
  · exact .inl eq
  · exact .inr m
  obtain ⟨α,t,rfl⟩ := (E.members _ _).mp m
  exact ((lt_ord.mp t).not_ge (reg.le_cof_ord.trans (E.cof_le_card_of_sequence s))).elim

end Ordinals

/-- Passing to a native diagram and back preserves the very same object code. -/
theorem simplified_code_iff {M : Structure.{v}} {E : Ordinals.{u,v} M}
    {α θ : Ordinal.{u}} {D : M.Domain}
    (base : Morass.Base E.zf (E.val omega0) (E.val α)) (le : α ≤ θ) :
    Morass.Simplified_d (pairs E.zf) (E.val α) (E.val θ) D ↔
      ∃ N : MorassDiagram (Order.succ α).ToType θ.ToType,
        ∃ C : Chart E D (Order.succ α) θ, C.Presents N ∧ C.Dimensions := by
  rw [← Morass.frame_iff base]
  constructor
  · intro s
    obtain ⟨C,h,d⟩ := Chart.of_frame le s
    exact ⟨_,C,C.presents h,d⟩
  rintro ⟨_,C,p,d⟩
  exact C.frame p.laws d

namespace Universe
variable {α θ : Ordinal.{u}} {κ : Cardinal.{u}}

theorem RegularInL.of_cardinal (unc : ℵ₀ < κ) (reg : κ.IsRegular) : RegularInL κ.ord :=
  ⟨omega0_lt_ord.mpr unc,inner.regular reg⟩

/-- Both directions use the same parameters, including the successor computed in L. -/
theorem native_morass_iff (h : RegularInL α) (t : SuccessorInL α θ) :
    NativeMorass inner α θ ↔
      Morass.Exists_d (pairs innerZF) (inner.val α) (inner.val θ) :=
  native_iff_realized.trans (morass_iff h t)

/-- Read the object derivation as an internally coded native diagram. -/
theorem morass_in_L (h : RegularInL α) (t : SuccessorInL α θ) :
    NativeMorass inner α θ :=
  native_morass_in_L_iff.mp
    (FirstOrderSemantics.sound_l zf Morass.statement_in_L_derives) α θ h t

/-- The internal regular cardinal alone suffices, even if it has
ceased to be a cardinal in the ambient universe. -/
theorem RegularInL.morass (h : RegularInL α) :
    ∃ θ, SuccessorInL α θ ∧ NativeMorass inner α θ := by
  obtain ⟨t,ht⟩ := ZF.exists_hartogsNumber innerZF (pairs innerZF) (inner.val α)
  obtain ⟨θ,rfl⟩ := inner_ordinals ht.1
  have s := (successor_iff α θ).mp ht
  exact ⟨θ,s,morass_in_L h s⟩

theorem morass_at_cardinal (unc : ℵ₀ < κ) (reg : κ.IsRegular) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      NativeMorass inner κ.ord θ := by
  obtain ⟨θ,b,t⟩ := successor_in_L κ
  exact ⟨θ,b,t,morass_in_L (.of_cardinal unc reg) t⟩

end Universe
end InfinitaryCombinatorics.Constructible
