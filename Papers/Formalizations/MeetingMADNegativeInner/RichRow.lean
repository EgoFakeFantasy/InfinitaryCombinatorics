import MadIdealRows
import YesMetaZFC.SetTheory.Filter.Internal
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Combinatorics.BlockWidth

/-!
# Native internally finite rich-packet rows
All packets, finite supports, witnesses and minima are actual objects
of the arbitrary model. The raw arity is expressed as the internal
finite tail k minus r, not as an external natural-number difference.
-/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRow_d / packetRow_m (w k S) in M using I :=
  ⟪k ∈ w ∧ ∀ Q ∈ S, Q ⊆ w ∧ Formula.satisfies_equinumerous_iff(k,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RichAt_d / richAt_m (w A U k r S) in M using I :=
  ⟪k ∈ w ∧ r ∈ k ∧ ∃ T, (∀ z, z ∈ T ↔ z ∈ k ∧ z ∉ r) ∧
    ∃ Y ∈ U, Y ⊆ w ∧ ∃ F, F ⊆ A ∧ finite_sat_l(w,F) ∧
      (∀ x ∈ Y, ∀ a ∈ F, x ∉ a) ∧
      ∀ p, p ⊆ Y → Formula.satisfies_equinumerous_iff(T,p) →
        ∃ Q ∈ S, Q ⊆ w ∧ Formula.satisfies_equinumerous_iff(k,Q) ∧ p ⊆ Q ∧
          ∀ x ∈ Q, x ∈ p ∨ ∃ a ∈ F, x ∈ a⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MinRich_d / minRich_m (w A U k r S) in M using I :=
  ⟪richAt_sat_l(w,A,U,k,r,S) ∧ ∀ s ∈ r, ¬ richAt_sat_l(w,A,U,k,s,S)⟫

/- Binary homogeneity for all internally finite arities. The companion
selective-ultrafilter construction discharges this genuine object-level
receiver; no external induction over the model's natural ordinals is used. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate RawHomFinite_d / rawHomFinite_m (w U) in M using I :=
  ⟪∀ T, finite_sat_l(w,T) → ∀ Y ∈ U, ∀ C,
    ∃ V ∈ U, V ⊆ Y ∧
      ((∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(T,p) → p ∈ C) ∨
       (∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(T,p) → p ∉ C))⟫

variable {w A U k r S S' : M.Domain}

/-- Literal row enlargement preserves every given rank witness. -/
theorem richAt_mono (h : RichAt_d pairs w A U k r S) (sub : M.MemberSubset S S') :
    RichAt_d pairs w A U k r S' := by
  obtain_dep ⟨hk,hr,T,hT,Y,hYU,hY,F,hFA,hfin,hdis,hpack⟩ := h
  refine ⟨hk,hr,T,hT,Y,hYU,hY,F,hFA,hfin,hdis,?_⟩
  intro p hp hsize
  obtain_dep ⟨Q,hQ,hQw,hsizeQ,hpQ,hQbound⟩ := hpack p hp hsize
  exact ⟨Q,sub Q hQ,hQw,hsizeQ,hpQ,hQbound⟩

/-- The all-card-k row has richness zero at any nonzero internal k. -/
theoremₛ fullRow_rich_zero (hw : M.IsOmega w) (hk : M.mem k w)
    {o : M.Domain} (ho : ∀ x, ¬ M.mem x o) (hok : M.mem o k)
    (hUw : M.mem w U)
    (full : ∀ Q, M.MemberSubset Q w → M.Equinumerous pairs k Q → M.mem Q S) :
    RichAt_d pairs w A U k o S := by
  refine ⟨hk,hok,k,fun z => ⟨fun hz => ⟨hz,ho z⟩,And.left⟩,
    w,hUw,fun _ h => h,o,fun x hx => (ho x hx).elim,
    ZF.finite_empty_l pairs zf hw ho,fun x hx a ha => (ho a ha).elim,?_⟩
  intro p hp hsize
  exact ⟨p,full p hp hsize,hp,hsize,fun _ h => h,fun _ h => Or.inl h⟩

/-- The least actual richness rank exists by native definable ordinal
minimum, not external well-foundedness of the model's naturals. -/
theoremₛ exists_minRich (hw : M.IsOmega w)
    (some : ∃ r, RichAt_d pairs w A U k r S) :
    ∃ r, MinRich_d pairs w A U k r S := by
  obtain_dep ⟨r,hr⟩ := some
  let ρ := (((((Definable.nilEnv w).push w).push A).push U).push k).push S
  let φ : UnarySchema 5 := {
    code := closedₛ richAt_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1) }
  have read s : φ.denote ρ s ↔ RichAt_d pairs w A U k s S :=
    readₛ richAt_sat_l pairs Z.1 (ρ.push s) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)
  have hro := ((hw.isOrdinal kp).mem hr.1).mem hr.2.1
  obtain_dep ⟨s,_,hs,hmin⟩ := ZF.ordinal_min_l zf φ ρ hro ((read r).mpr hr)
  exact ⟨s,(read s).mp hs,fun t ht hh => hmin t ht ((read t).mpr hh)⟩

theorem minRich_unique {r' : M.Domain} (hw : M.IsOmega w)
    (h : MinRich_d pairs w A U k r S) (h' : MinRich_d pairs w A U k r' S) :
    r = r' := by
  have hr := ((hw.isOrdinal kp).mem h.1.1).mem h.1.2.1
  have hr' := ((hw.isOrdinal kp).mem h'.1.1).mem h'.1.2.1
  rcases KP.ordinal_trichotomy_l kp hr hr' with e | lt | gt
  · exact e
  · exact (h'.2 r lt h.1).elim
  · exact (h.2 r' gt h'.1).elim

/-- A subrow retaining the old rank retains its exact minimum. -/
theorem minRich_subrow (h : MinRich_d pairs w A U k r S)
    (sub : M.MemberSubset S' S) (rich : RichAt_d pairs w A U k r S') :
    MinRich_d pairs w A U k r S' :=
  ⟨rich,fun t ht hlow => h.2 t ht (richAt_mono Z hlow sub)⟩

end Formalizations.MeetingMADNegativeInner

