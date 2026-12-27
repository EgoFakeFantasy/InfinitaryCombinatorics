import Formalizations.MeetingMADNegativeInner.RichMask

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ParallelEraseAt_d / parallelEraseAt_m (w A) in M using I :=
  ⟪∀ P Q C B D, finite_sat_l(w,P) → Formula.satisfies_equinumerous_iff(P,Q) →
    A ⊆ P → C ⊆ Q → Formula.satisfies_equinumerous_iff(A,C) →
    (∀ x, x ∈ B ↔ x ∈ P ∧ x ∉ A) →
    (∀ x, x ∈ D ↔ x ∈ Q ∧ x ∉ C) →
    Formula.satisfies_equinumerous_iff(B,D)⟫

/-- Native finite cardinal cancellation for arbitrary equal-size removed
subsets, not merely identical physical subsets. -/
theoremₛ parallel_erase_finite {w : M.Domain} (hw : M.IsOmega w) :
    ∀ A, Finite_d pairs w A → ParallelEraseAt_d pairs w A := by
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := {code := closedₛ parallelEraseAt_m (.bound 1) .newest}
  have read A : φ.denote ρ A ↔ ParallelEraseAt_d pairs w A :=
    readₛ parallelEraseAt_sat_l pairs Z.1 (ρ.push A) (.bound 1) .newest
  intro A fin
  apply (read A).mp
  apply ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ A fin
  · intro E empty
    apply (read E).mpr
    intro P Q C B D _ eq _ _ ce eb ed
    obtain_dep ⟨g,gb⟩ := ce
    have ec x : ¬ M.mem x C := by
      intro hx
      obtain_dep ⟨i,hi,_⟩ := gb.2 x hx
      exact empty i hi
    have bp := Z.1.eq_of_same_members B P (fun x => (eb x).trans
      ⟨And.left,fun h => ⟨h,empty x⟩⟩)
    have dq := Z.1.eq_of_same_members D Q (fun x => (ed x).trans
      ⟨And.left,fun h => ⟨h,ec x⟩⟩)
    exact bp.symm ▸ dq.symm ▸ eq
  · intro S a A sf ih ins
    apply (read A).mpr
    intro P Q C B D fp eq ap cq ac eb ed
    by_cases ha : M.mem a S
    · have same := Z.1.eq_of_same_members A S (fun x => (ins x).trans
          ⟨fun h => h.elim id (fun e => e.symm ▸ ha),Or.inl⟩)
      subst A
      exact ((read S).mp ih) P Q C B D fp eq ap cq ac eb ed
    · have sp : M.MemberSubset S P := fun x hx => ap x ((ins x).mpr (Or.inl hx))
      obtain_dep ⟨g,gb⟩ := ac
      obtain_dep ⟨b,bc,ab⟩ := gb.1.1.2.2 a ((ins a).mpr (Or.inr rfl))
      obtainₛ H,hlaw := ⟪x ∈ C | x ≠ b⟫
      have full : Finite_d pairs w A := ZF.finite_subset_l pairs zf fp ap
      have eqSH : M.Equinumerous pairs S H := erase_finite_equinumerous Z hw full ⟨g,gb⟩
        ((ins a).mpr (Or.inr rfl)) bc
        (fun x => ⟨fun hx => ⟨(ins x).mpr (Or.inl hx),fun e => ha (e ▸ hx)⟩,
          fun hx => ((ins x).mp hx.1).elim id (fun e => (hx.2 e).elim)⟩) hlaw
      have hq : M.MemberSubset H Q := fun x hx => cq x ((hlaw x).mp hx).1
      obtainₛ X,xlaw := ⟪x ∈ P | x ∉ S⟫
      obtainₛ Y,ylaw := ⟪x ∈ Q | x ∉ H⟫
      have eqXY := ((read S).mp ih) P Q H X Y fp eq sp hq eqSH xlaw ylaw
      have fx := ZF.finite_subset_l pairs zf fp (fun x hx => ((xlaw x).mp hx).1)
      have ax : M.mem a X := (xlaw a).mpr ⟨ap a ((ins a).mpr (Or.inr rfl)),ha⟩
      have by' : M.mem b Y := (ylaw b).mpr ⟨cq b bc,fun hx => ((hlaw b).mp hx).2 rfl⟩
      have eraseB x : M.mem x B ↔ M.mem x X ∧ x ≠ a := by
        rw [eb x,xlaw x,ins x]
        exact ⟨fun h => ⟨⟨h.1,fun hs => h.2 (Or.inl hs)⟩,fun e => h.2 (Or.inr e)⟩,
          fun h => ⟨h.1.1,fun h' => h'.elim h.1.2 h.2⟩⟩
      have eraseD x : M.mem x D ↔ M.mem x Y ∧ x ≠ b := by
        rw [ed x,ylaw x,hlaw x]
        exact ⟨fun h => ⟨⟨h.1,fun hs => h.2 hs.1⟩,fun e => h.2 (e.symm ▸ bc)⟩,
          fun h => ⟨h.1.1,fun hc => h.1.2 ⟨hc,h.2⟩⟩⟩
      exact erase_finite_equinumerous Z hw fx eqXY ax by' eraseB eraseD

/-- Remaining raw positions after raising the anchor rank. -/
theoremₛ mask_remaining_size {w k r T d C s E P T' : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (_hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (dT : M.Equinumerous pairs d T) (cd : M.MemberSubset C d)
    (hs : M.mem s k) (rs : M.MemberSubset r s)
    (eLaw : ∀ x, M.mem x E ↔ M.mem x s ∧ ¬ M.mem x r)
    (ec : M.Equinumerous pairs E C)
    (pLaw : ∀ x, M.mem x P ↔ M.mem x d ∧ ¬ M.mem x C)
    (tLaw : ∀ x, M.mem x T' ↔ M.mem x k ∧ ¬ M.mem x s) :
    M.Equinumerous pairs P T' := by
  have tsub : M.MemberSubset T k := fun x hx => ((hT x).mp hx).1
  have tf : Finite_d pairs w T := ⟨k,hk,CantorMass.inc Z tsub⟩
  have et : M.MemberSubset E T := fun x hx => (hT x).mpr ⟨
    ((hw.isOrdinal kp).mem hk).transitive s hs x ((eLaw x).mp hx).1,((eLaw x).mp hx).2⟩
  have ef := ZF.finite_subset_l pairs zf tf et
  have erase x : M.mem x T' ↔ M.mem x T ∧ ¬ M.mem x E := by
    rw [tLaw x,hT x,eLaw x]
    exact ⟨fun h => ⟨⟨h.1,fun hr => h.2 (rs x hr)⟩,fun he => h.2 he.1⟩,
      fun h => ⟨h.1.1,fun hx => h.2 ⟨hx,h.1.2⟩⟩⟩
  exact (((parallel_erase_finite Z hw E ef) T d C T' P tf
    (dT.symm zf pairs) et cd ec erase pLaw).symm zf pairs)

/-- A newly minimized row rank no larger than the raised rank is
split-covered by the old rank and the positional menu width. -/
theoremₛ raised_rank_split {w k r s E C h r' : M.Domain}
    (_hw : M.IsOmega w) (_hk : M.mem k w) (_hr' : M.mem r' k)
    (_hs : M.mem s k) (rr' : M.MemberSubset r r')
    (r's : M.MemberSubset r' s)
    (eLaw : ∀ x, M.mem x E ↔ M.mem x s ∧ ¬ M.mem x r)
    (ec : M.Equinumerous pairs E C) (ch : M.CardinalLessOrEqual pairs C h) :
    LocalSplit_d pairs r' r h := by
  obtainₛ D,dLaw := ⟪x ∈ r' | x ∉ r⟫
  obtain_dep ⟨g,gb⟩ := ec
  exact ⟨r,D,fun x => ⟨fun hx => (Classical.em (M.mem x r)).elim Or.inl
    (fun hn => .inr ((dLaw x).mpr ⟨hx,hn⟩)),
    fun h => h.elim (rr' x) (fun hd => ((dLaw x).mp hd).1)⟩,
    CantorMass.inc Z (fun _ h => h),
    CantorMass.trans Z (CantorMass.inc Z (fun x hx => (eLaw x).mpr
      ⟨r's x ((dLaw x).mp hx).1,((dLaw x).mp hx).2⟩))
      (CantorMass.trans Z ⟨g,gb.1⟩ ch)⟩

#print axioms parallel_erase_finite
#print axioms mask_remaining_size
#print axioms raised_rank_split
end Formalizations.MeetingMADNegativeInner
