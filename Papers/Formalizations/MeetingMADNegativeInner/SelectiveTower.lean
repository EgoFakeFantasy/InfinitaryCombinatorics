import Formalizations.MeetingMADNegativeInner.PositiveRamseyReceiver
import Formalizations.MeetingMADNegativeInner.PositiveSparse
import CHTower

/-!
# Model-internal CH positive homogeneous tower

Each stage is a true positive real for the same original MAD ideal,
almost below all predecessor levels, and homogeneous for the pair
relation assigned to its actual ordinal index.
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

variable {w A X R κ P D E : M.Domain}

theoremₛ positive_ramsey (hw : M.IsOmega w) (fam : MadFamily_d pairs w A)
    (pos : Positive_d pairs w A X) :
    ∃ Y, Positive_d pairs w A Y ∧ M.MemberSubset Y X ∧ HomPair_d M R Y :=
  positive_ramsey_of_sparse Z hw fam (fun _ _ vp ff => positive_sparse Z hw fam vp ff) pos

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MeetsTask_d / meetsTask_m (w A E F i X) in M using I :=
  ⟪Positive_d(w,A,X) ∧ (∀ R, entry_sat_l(R,i,E) → homPair_sat_l(R,X)) ∧
    ∀ j ∈ i, ∀ Y, entry_sat_l(j,Y,F) → tailSub_sat_l(w,X,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SelectiveAt_d / selectiveAt_m (w A E F i) in M using I :=
  ⟪∀ X, entry_sat_l(i,X,F) → MeetsTask_d(w,A,E,F,i,X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SelectiveRequest_d / selectiveRequest_m (w A κ E H X) in M using I :=
  ⟪∀ i ∈ κ, Formula.satisfies_isDomain_iff(i,H) → MeetsTask_d(w,A,E,H,i,X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SelectiveExtend_d / selectiveExtend_m (w A κ E P H X) in M using I :=
  ⟪(∃ Y ∈ P, SelectiveRequest_d(w,A,κ,E,H,Y)) → SelectiveRequest_d(w,A,κ,E,H,X)⟫

/-- Internal recursion selects a genuine task extension when one
exists; the separate level induction verifies totality at every
actual history. -/
theoremₛ selective_recurse (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (A E : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo pairs F κ P ∧ ∀ i, M.mem i κ → ∀ X, Entry_d M i X F →
      ∃ H, M.IsRestrictionOf pairs H F i ∧ SelectiveExtend_d pairs w A κ E P H X := by
  obtain_dep ⟨W,prod⟩ := ZF.exists_cartesianProduct zf pairs κ P
  obtain_dep ⟨V,pv⟩ := ZF.exists_powerSet zf W
  let η := (((((Definable.nilEnv E).push w).push A).push κ).push E).push P
  let φ : BinarySchema 5 := {
    code := closedₛ selectiveExtend_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law H X : φ.denote η H X ↔ SelectiveExtend_d pairs w A κ E P H X :=
    readₛ selectiveExtend_sat_l pairs Z.1 ((η.push H).push X)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := V) (Y := P) (by
    intro H _
    by_cases ok : ∃ X, M.mem X P ∧ SelectiveRequest_d pairs w A κ E H X
    · obtain_dep ⟨X,hx,req⟩ := ok
      exact ⟨X,hx,(law H X).mpr (fun _ => req)⟩
    exact ⟨w,(power w).mpr (fun _ h => h),(law H w).mpr (fun h => (ok h).elim)⟩)
  have bounded H (h : M.IsSequenceInBelow pairs H κ P) : M.mem H V := by
    obtain_dep ⟨_,a,ha,_,seq⟩ := h
    apply (pv H).mpr
    intro p hp
    obtain_dep ⟨i,X,code⟩ := seq.1.1 p hp
    have ix : Entry_d M i X H := ⟨p,code,hp⟩
    exact (prod p).mpr ⟨i,one.1.transitive a ha i (seq.input_mem_of_pairMember ix),
      X,seq.output_mem_of_pairMember ix,code⟩
  let ρ := (Definable.nilEnv G).push G
  let ψ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have edge H X : ψ.denote ρ H X ↔ Entry_d M H X G :=
    readₛ entry_sat_l M Z.1 ((ρ.push H).push X) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨F,⟨_,seq⟩,recs⟩ := ZF.recursiveSequenceIn_exists zf pairs ρ ψ
    (target := P) one.1 one.1 (Or.inl rfl) (by
      intro H hh
      obtain_dep ⟨X,_,hx⟩ := fn.2.2 H (bounded H hh)
      exact ⟨X,(edge H X).mpr hx,fun Y hy => fn.1.2 H Y X ((edge H Y).mp hy) hx⟩)
    (fun H X _ hx => fn.output_mem_of_pairMember ((edge H X).mp hx))
  refine ⟨F,seq,fun i hi X ix => ?_⟩
  obtain_dep ⟨H,rest,hx⟩ := recs i hi X ix
  exact ⟨H,rest,(law H X).mp (pick H X ((edge H X).mp hx))⟩

/-- All stages of the native tower are genuinely positive and meet
the assigned pair task, with every bounded history read literally. -/
theoremₛ selective_tower (hw : M.IsOmega w) (fam : MadFamily_d pairs w A)
    (one : M.IsHartogsNumber pairs κ w) (power : M.IsPowerSetOf P w)
    (enum : M.IsSetInjectionFromTo pairs E D κ) :
    ∃ F, M.IsSetFunctionFromTo pairs F κ P ∧ ∀ i, M.mem i κ → SelectiveAt_d pairs w A E F i := by
  obtain_dep ⟨F,seq,step⟩ := selective_recurse Z one power A E
  let η := ((((Definable.nilEnv E).push w).push A).push E).push F
  let φ : UnarySchema 4 := { code := closedₛ selectiveAt_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : φ.denote η i ↔ SelectiveAt_d pairs w A E F i :=
    readₛ selectiveAt_sat_l pairs Z.1 (η.push i) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  refine ⟨F,seq,fun a ha => (law a).mp ?_⟩
  apply (one.1.mem ha).inductionWithin (φ.denote η)
  · obtain_dep ⟨C,hc⟩ := ZF.separation_exists_d zf φ.neg η a
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using hc i⟩
  intro i ord le ih
  have hi := le.elim (fun eq => eq.symm ▸ ha) (fun ia => one.1.transitive a ha i ia)
  apply (law i).mpr
  intro X ix
  obtain_dep ⟨H,rest,extend⟩ := step i hi X ix
  have dom := rest.isDomainOf seq.2.1 (one.1.transitive.memberSubset hi)
  have fn : M.IsSetFunction pairs H := ⟨rest.1,fun j Y V h g =>
    seq.1.2 j Y V ((rest.2 j Y).mp h).2 ((rest.2 j V).mp g).2⟩
  obtain_dep ⟨L,range⟩ := ZF.exists_range_of_setFunction zf pairs fn dom
  have count := small_range Z (hw.isOrdinal kp) ((one.2 i ord).mp hi) fn dom range
  have prev j Y (jy : Entry_d M j Y H) : MeetsTask_d pairs w A E F j Y :=
    (law j).mp (ih j ((rest.2 j Y).mp jy).1) Y ((rest.2 j Y).mp jy).2
  have pos Y (hy : M.mem Y L) : Positive_d pairs w A Y := by
    obtain_dep ⟨j,jy⟩ := (range Y).mp hy
    exact (prev j Y jy).1
  have linear Y (hy : M.mem Y L) V (hv : M.mem V L) :
      TailSub_d M w Y V ∨ TailSub_d M w V Y := by
    obtain_dep ⟨j,jy⟩ := (range Y).mp hy
    obtain_dep ⟨k,kv⟩ := (range V).mp hv
    obtain_dep ⟨ji,jf⟩ := (rest.2 j Y).mp jy
    obtain_dep ⟨ki,kf⟩ := (rest.2 k V).mp kv
    rcases ord.wellOrder.linear.compare j ji k ki with eq | jk | kj
    · have same := Z.1.eq_of_same_members j k eq
      subst k
      have e := seq.1.2 j Y V jf kf
      subst V
      obtain_dep ⟨o,_,ho⟩ := hw.1.1
      exact Or.inl ⟨o,ho,fun _ h _ => h⟩
    · exact Or.inr ((prev k V kv).2.2 j jk Y jf)
    exact Or.inl ((prev j Y jy).2.2 k kj V kf)
  obtain_dep ⟨U,big,almost⟩ := positive_countable_tower Z hw fam count pos linear
  have good : ∃ V, Positive_d pairs w A V ∧ M.MemberSubset V U ∧
      ∀ R, Entry_d M R i E → HomPair_d M R V := by
    by_cases has : ∃ R, Entry_d M R i E
    · obtain_dep ⟨R,ri⟩ := has
      obtain_dep ⟨V,hv,vu,mono⟩ := positive_ramsey Z hw fam big (R := R)
      exact ⟨V,hv,vu,fun R' r'i => enum.2 R R' i ri r'i ▸ mono⟩
    exact ⟨U,big,fun _ h => h,fun R ri => (has ⟨R,ri⟩).elim⟩
  obtain_dep ⟨V,vp,vu,vmono⟩ := good
  have req : SelectiveRequest_d pairs w A κ E H V := by
    intro j _ hj
    have eq := hj.eq Z.1 dom
    subst j
    refine ⟨vp,vmono,fun k _ Y ky => ?_⟩
    obtain_dep ⟨n,hn,tail⟩ := almost Y ((range Y).mpr ⟨k,ky⟩)
    exact ⟨n,hn,fun x hx nx => tail x (vu x hx) nx⟩
  obtain ⟨inf,mono,chain⟩ := extend ⟨V,(power V).mpr vp.1,req⟩ i hi dom
  exact ⟨inf,mono,fun j ji Y jy => chain j ji Y ((rest.2 j Y).mpr ⟨ji,jy⟩)⟩

#print axioms positive_ramsey
#print axioms selective_tower
end Formalizations.MeetingMADNegativeInner
