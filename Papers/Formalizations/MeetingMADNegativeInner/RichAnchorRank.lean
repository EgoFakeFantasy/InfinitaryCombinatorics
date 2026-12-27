import Formalizations.MeetingMADNegativeInner.RichMenu
import FiniteMass

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Two actual singleton sets have equal cardinality. -/
theoremₛ singleton_equinumerous {A B a b : M.Domain}
    (ha : ∀ x, M.mem x A ↔ x = a) (hb : ∀ x, M.mem x B ↔ x = b) :
    M.Equinumerous pairs A B := by
  obtainₛ f,fn,edge := ⟪x ∈ A ↦ y ∈ B | y = b⟫ using pairs
  refine ⟨f,⟨fn,?_⟩,?_⟩
  · intro x y v xv yv
    exact ((ha x).mp (fn.input_mem_of_pairMember xv)).trans
      ((ha y).mp (fn.input_mem_of_pairMember yv)).symm
  · intro y hy
    exact ⟨a,(ha a).mpr rfl,(edge a y).mpr ⟨(ha a).mpr rfl,(hb y).mp hy⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AnchorRank_d / anchorRank_m (k r T C) in M using I :=
  ⟪¬ Formula.satisfies_cardinalLessOrEqual_iff(T,C) →
    ∃ s ∈ k, r ⊆ s ∧ ∃ E, (∀ x, x ∈ E ↔ x ∈ s ∧ x ∉ r) ∧
      Formula.satisfies_equinumerous_iff(E,C)⟫

/-- Convert a proper finite anchor count to an actual rank s<k.
The increment is exactly the literal ordinal interval s minus r,
equicardinal to C. Native finite-set induction, not external arithmetic. -/
theoremₛ anchor_rank_from_small {w k r T C : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (fin : Finite_d pairs w C) (small : ¬ M.CardinalLessOrEqual pairs T C) :
    ∃ s, M.mem s k ∧ M.MemberSubset r s ∧ ∃ E,
      (∀ x, M.mem x E ↔ M.mem x s ∧ ¬ M.mem x r) ∧ M.Equinumerous pairs E C := by
  let ρ := (((Definable.nilEnv k).push k).push r).push T
  let φ : UnarySchema 3 := { code := closedₛ anchorRank_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ AnchorRank_d pairs k r T X :=
    readₛ anchorRank_sat_l pairs Z.1 (ρ.push X) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ C from (read C).mp h small
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ C fin
  · intro E empty
    apply (read E).mpr
    intro _
    refine ⟨r,hr,fun _ h => h,E,fun x => ⟨fun hx => (empty x hx).elim,fun h => (h.2 h.1).elim⟩,?_⟩
    exact Structure.Equinumerous.refl zf pairs E
  intro B x C' _ ih ins
  apply (read C').mpr
  intro hn
  have bsub : M.MemberSubset B C' := fun y hy => (ins y).mpr (.inl hy)
  have bsmall : ¬ M.CardinalLessOrEqual pairs T B := fun h =>
    hn (CantorMass.trans Z h (CantorMass.inc Z bsub))
  obtain_dep ⟨s,hs,hrs,E,he,eq⟩ := (read B).mp ih bsmall
  by_cases hx : M.mem x B
  · have be : B = C' := Z.1.eq_of_same_members B C' (fun y =>
        ⟨bsub y,fun h => ((ins y).mp h).elim id (fun e => e.symm ▸ hx)⟩)
    exact ⟨s,hs,hrs,E,he,be ▸ eq⟩
  have sw := (hw.isOrdinal kp).transitive k hk s hs
  obtain_dep ⟨s',succ,s'w⟩ := hw.1.2 s sw
  have s'k : M.MemberSubset s' k := fun y hy =>
    ((succ y).mp hy).elim (((hw.isOrdinal kp).mem hk).transitive s hs y)
      (fun e => Z.1.eq_of_same_members y s e ▸ hs)
  have sr : ¬ M.mem s r := fun h => KP.mem_irrefl_d kp s (hrs s h)
  obtainₛ Es,oneS := ⟪{s}⟫
  obtainₛ Xx,oneX := ⟪{x}⟫
  obtainₛ E',union := ⟪E ∪ Es⟫
  have hE' y : M.mem y E' ↔ M.mem y s' ∧ ¬ M.mem y r := by
    constructor
    · intro hy
      rcases (union y).mp hy with h | h
      · exact ⟨(succ y).mpr (.inl ((he y).mp h).1),((he y).mp h).2⟩
      · have e := (oneS y).mp h
        exact ⟨(succ y).mpr (.inr (e ▸ (fun z => Iff.rfl))),fun h => sr (e ▸ h)⟩
    · rintro ⟨hy,hnr⟩
      rcases (succ y).mp hy with h | e
      · exact (union y).mpr (.inl ((he y).mpr ⟨h,hnr⟩))
      · exact (union y).mpr (.inr ((oneS y).mpr (Z.1.eq_of_same_members y s e)))
  have disE : ∀ y, M.mem y E → ¬ M.mem y Es := fun y hy h =>
    KP.mem_irrefl_d kp s (((oneS y).mp h) ▸ ((he y).mp hy).1)
  have disB : ∀ y, M.mem y B → ¬ M.mem y Xx := fun y hy h =>
    hx (((oneX y).mp h) ▸ hy)
  have cUnion y : M.mem y C' ↔ M.mem y B ∨ M.mem y Xx :=
    (ins y).trans (or_congr Iff.rfl (oneX y).symm)
  have eq' : M.Equinumerous pairs E' C' :=
    equinumerous_disjoint_union Z eq (singleton_equinumerous Z oneS oneX) union cUnion disE disB
  have hs' : M.mem s' k := by
    rcases KP.ordinal_trichotomy_l kp ((hw.isOrdinal kp).mem s'w) ((hw.isOrdinal kp).mem hk) with e | lt | gt
    · have te : T = E' := Z.1.eq_of_same_members T E' (fun y => (hT y).trans (e ▸ (hE' y).symm))
      obtain_dep ⟨f,hf⟩ := eq'
      exact (hn ⟨f,te.symm ▸ hf.1⟩).elim
    · exact lt
    · exact (KP.mem_irrefl_d kp k (s'k k gt)).elim
  exact ⟨s',hs',fun y hy => (succ y).mpr (.inl (hrs y hy)),E',hE',eq'⟩

end Formalizations.MeetingMADNegativeInner

