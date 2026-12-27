import Formalizations.MeetingMADNegativeInner.RichRow

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Combinatorics
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w A U k r S S0 S1 : M.Domain}

/-- Whichever binary color has a lift on every raw packet in a homogeneous
positive base inherits the exact original richness witness. -/
theoremₛ richAt_binary (hRam : RawHomFinite_d pairs w U)
    (h : RichAt_d pairs w A U k r S)
    (cover : ∀ Q, M.mem Q S → M.mem Q S0 ∨ M.mem Q S1) :
    RichAt_d pairs w A U k r S0 ∨ RichAt_d pairs w A U k r S1 := by
  obtain_dep ⟨hk,hr,T,hT,Y,hYU,hY,F,hFA,hfin,hdis,hpack⟩ := h
  have hTfin : Finite_d pairs w T :=
    ⟨k,hk,ZF.exists_inclusionInjection zf pairs (fun z hz => ((hT z).mp hz).1)⟩
  obtainₛ C,read := ⟪p ∈ 𝒫(Y) |
    Formula.satisfies_equinumerous_iff(T,p) ∧
    ∃ Q ∈ S0, Q ⊆ w ∧ Formula.satisfies_equinumerous_iff(k,Q) ∧ p ⊆ Q ∧
      ∀ x ∈ Q, x ∈ p ∨ ∃ a ∈ F, x ∈ a⟫ using pairs
  obtain_dep ⟨V,hVU,hVY,hhom⟩ := hRam T hTfin Y hYU C
  have hVw : M.MemberSubset V w := fun x hx => hY x (hVY x hx)
  have hVdis : ∀ x, M.mem x V → ∀ a, M.mem a F → ¬ M.mem x a :=
    fun x hx => hdis x (hVY x hx)
  rcases hhom with yes | no
  · refine Or.inl ⟨hk,hr,T,hT,V,hVU,hVw,F,hFA,hfin,hVdis,?_⟩
    intro p hp hs
    exact ((read p).mp (yes p hp hs)).2.2
  · refine Or.inr ⟨hk,hr,T,hT,V,hVU,hVw,F,hFA,hfin,hVdis,?_⟩
    intro p hp hs
    have hpy : M.MemberSubset p Y := fun x hx => hVY x (hp x hx)
    obtain_dep ⟨Q,hQ,hQw,hsize,hpQ,hbound⟩ := hpack p hpy hs
    rcases cover Q hQ with h0 | h1
    · exact (no p hp hs ((read p).mpr ⟨hpy,hs,Q,h0,hQw,hsize,hpQ,hbound⟩)).elim
    · exact ⟨Q,h1,hQw,hsize,hpQ,hbound⟩

/-- A free internal ultrafilter gives a raw packet for every actual finite
tail size, so richness cannot be a vacuous universal assertion. -/
theoremₛ richAt_nonempty (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (h : RichAt_d pairs w A U k r S) : ∃ Q, M.mem Q S := by
  obtain_dep ⟨hk,hr,T,hT,Y,hYU,hY,F,hFA,hfin,hdis,hpack⟩ := h
  have tsub : M.MemberSubset T k := fun z hz => ((hT z).mp hz).1
  have ko := (hw.isOrdinal kp).mem hk
  obtain_dep ⟨d,g,hd,hg⟩ := ZF.bounded_cardinal_l pairs zf ko
    (ZF.exists_inclusionInjection zf pairs tsub)
  have hdk : M.mem d k ∨ d = k := by
    rcases KP.ordinal_trichotomy_l kp hd.1 ko with e | lt | gt
    · exact Or.inr e
    · exact Or.inl lt
    · obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs tsub
      have hle := ZF.exists_compositionInjection zf pairs hg.1 hj
      exact (ZF.cardinal_not_le_member_l pairs zf hd gt hle).elim
  have hdw : M.mem d w := hdk.elim (fun hh => (hw.isOrdinal kp).transitive k hk d hh)
    (fun e => e.symm ▸ hk)
  have hn : ¬ M.CardinalLessOrEqual pairs Y d := fun hh => free Y hYU ⟨d,hdw,hh⟩
  obtain_dep ⟨p,hp,hs⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) hd.1 hY hn
  have eq : M.Equinumerous pairs d T := ⟨g,hg⟩
  have htp : M.Equinumerous pairs T p := (eq.symm zf pairs).trans zf pairs hs
  obtain_dep ⟨Q,hQ,_,_,_,_⟩ := hpack p hp htp
  exact ⟨Q,hQ⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RichFiniteCover_d / richFiniteCover_m (w A U k r F) in M using I :=
  ⟪∀ S, richAt_sat_l(w,A,U,k,r,S) →
    (∀ Q ∈ S, ∃ C ∈ F, Q ∈ C) →
    ∃ C ∈ F, richAt_sat_l(w,A,U,k,r,C)⟫

/-- Arbitrary internally finite covers, not merely a meta-level fixed
number of colors. The induction schema is a formula of the model. -/
theoremₛ richAt_finite_cover (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (hRam : RawHomFinite_d pairs w U) {F : M.Domain}
    (fin : Finite_d pairs w F) (h : RichAt_d pairs w A U k r S)
    (cover : ∀ Q, M.mem Q S → ∃ C, M.mem C F ∧ M.mem Q C) :
    ∃ C, M.mem C F ∧ RichAt_d pairs w A U k r C := by
  let ρ := (((((Definable.nilEnv w).push w).push A).push U).push k).push r
  let φ : UnarySchema 5 := {
    code := closedₛ richFiniteCover_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read G : φ.denote ρ G ↔ RichFiniteCover_d pairs w A U k r G :=
    readₛ richFiniteCover_sat_l pairs Z.1 (ρ.push G) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices ht : φ.denote ρ F from (read F).mp ht S h cover
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ F fin
  · intro E empty
    apply (read E).mpr
    intro R rich cov
    obtain_dep ⟨Q,hQ⟩ := richAt_nonempty Z hw free rich
    obtain_dep ⟨C,hC,_⟩ := cov Q hQ
    exact (empty C hC).elim
  intro G C H _ ih ins
  apply (read H).mpr
  intro R rich cov
  obtainₛ V,readV := ⟪⋃G⟫
  have hc : ∀ Q, M.mem Q R → M.mem Q V ∨ M.mem Q C := by
    intro Q hQ
    obtain_dep ⟨D,hD,hQD⟩ := cov Q hQ
    rcases (ins D).mp hD with hg | e
    · exact Or.inl ((readV Q).mpr ⟨D,hg,hQD⟩)
    · exact Or.inr (e ▸ hQD)
  rcases richAt_binary Z hRam rich hc with hV | hC
  · obtain_dep ⟨D,hD,hrich⟩ := (read G).mp ih V hV (fun Q hQ => (readV Q).mp hQ)
    exact ⟨D,(ins D).mpr (Or.inl hD),hrich⟩
  · exact ⟨C,(ins C).mpr (Or.inr rfl),hC⟩

theorem minRich_finite_partition (hw : M.IsOmega w)
    (free : ∀ Y, M.mem Y U → ¬ Finite_d pairs w Y)
    (hRam : RawHomFinite_d pairs w U) {F : M.Domain}
    (fin : Finite_d pairs w F) (h : MinRich_d pairs w A U k r S)
    (cover : ∀ Q, M.mem Q S → ∃ C, M.mem C F ∧ M.mem Q C)
    (cells : ∀ C, M.mem C F → M.MemberSubset C S) :
    ∃ C, M.mem C F ∧ MinRich_d pairs w A U k r C := by
  obtain_dep ⟨C,hC,hr⟩ := richAt_finite_cover Z hw free hRam fin h.1 cover
  exact ⟨C,hC,minRich_subrow Z h (cells C hC) hr⟩

end Formalizations.MeetingMADNegativeInner

