import Formalizations.MeetingMADNegativeInner.DyadicFiniteBudget
import Formalizations.MeetingMADNegativeInner.ObjectNoMeasurable

/-! The literal finite-arity object language endpoint for the negative
model. The source is one canonical dyadic summable ideal, NOT a
universal assertion about all analytic P-ideals. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate DyadicPreimage_d / dyadicPreimage_m (W h X Y) in M :=
  ⟪∀ p, p ∈ Y ↔ p ∈ W ∧ ∃ a ∈ X, entry_sat_l(p,a,h)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicPreimageSmall_d / dyadicPreimageSmall_m (w K W h X) in M using I :=
  ⟪∃ Y, dyadicPreimage_sat_l(W,h,X,Y) ∧ dyadicSmall_sat_l(w,K,W,Y)⟫

variable (M : Structure.{u}) in
set_predicate DyadicRowInjective_d / dyadicRowInjective_m (h) in M :=
  ⟪∀ i a b p q z, kpair_sat_l(p,i,a) → kpair_sat_l(q,i,b) →
    entry_sat_l(p,z,h) → entry_sat_l(q,z,h) → Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicReduction_d / dyadicReduction_m (w K W A h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,W,w) ∧
    ∀ X, Mad.idealSmall_sat_l(w,A,X) → dyadicPreimageSmall_sat_l(w,K,W,h,X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicAllMad_d / dyadicAllMad_m () bound in M using I :=
  ⟪∃ w K W, Formula.satisfies_isOmega_iff(w) ∧ dyadicGrid_sat_l(w,K,W) ∧
    ∀ A, madFamily_sat_l(w,A) → ∃ h, dyadicReduction_sat_l(w,K,W,A,h)⟫

noncomputable def fixedDyadicAllMadSentence : Sentence :=
  ⟨dyadicAllMad_m,dyadicAllMad_m_freeClosed⟩

variable {w K W A h X Y : M.Domain}

include Z in
theorem dyadic_preimage_exists (W h X : M.Domain) : ∃ Y, DyadicPreimage_d M W h X Y := by
  obtainₛ Y,law := ⟪p ∈ W | ∃ a ∈ X, entry_sat_l(p,a,h)⟫
  exact ⟨Y,law⟩

include Z in
theorem dyadic_preimage_unique (p : DyadicPreimage_d M W h X Y) {Y'}
    (q : DyadicPreimage_d M W h X Y') : Y = Y' := by
  exact Z.1.eq_of_same_members Y Y' (fun a => (p a).trans (q a).symm)

theorem dyadic_preimage_small_down (p : DyadicPreimageSmall_d pairs w K W h X)
    {Y} (sub : M.MemberSubset Y X) : DyadicPreimageSmall_d pairs w K W h Y := by
  obtain ⟨U,hU,small⟩ := p
  obtain ⟨V,hV⟩ := dyadic_preimage_exists Z W h Y
  refine ⟨V,hV,dyadic_small_downward Z U V small (fun p hp => ?_)⟩
  obtain ⟨pw,a,ay,pa⟩ := (hV p).mp hp
  exact (hU p).mpr ⟨pw,a,sub a ay,pa⟩

theorem dyadic_preimage_small_union (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    {U} (hu : M.IsUnionOfTwo U X Y) (p : DyadicPreimageSmall_d pairs w K W h X)
    (q : DyadicPreimageSmall_d pairs w K W h Y) : DyadicPreimageSmall_d pairs w K W h U := by
  obtain ⟨T,hT,st⟩ := p
  obtain ⟨V,hV,sv⟩ := q
  obtain ⟨J,hJ⟩ := dyadic_preimage_exists Z W h U
  have union : M.IsUnionOfTwo J T V := by
    intro p
    constructor
    · rintro hp
      obtain ⟨pw,a,au,pa⟩ := (hJ p).mp hp
      exact ((hu a).mp au).elim (fun ax => .inl ((hT p).mpr ⟨pw,a,ax,pa⟩))
        (fun ay => .inr ((hV p).mpr ⟨pw,a,ay,pa⟩))
    · intro z
      rcases z with z | z
      · obtain ⟨pw,a,ax,pa⟩ := (hT p).mp z
        exact (hJ p).mpr ⟨pw,a,(hu a).mpr (.inl ax),pa⟩
      · obtain ⟨pw,a,ay,pa⟩ := (hV p).mp z
        exact (hJ p).mpr ⟨pw,a,(hu a).mpr (.inr ay),pa⟩
  exact ⟨J,hJ,dyadic_small_union Z hw grid union st sv⟩

theorem dyadic_preimage_small_empty (hw : M.IsOmega w) {o} (empty : ∀ x, ¬ M.mem x o) :
    DyadicPreimageSmall_d pairs w K W h o := by
  have pre : DyadicPreimage_d M W h o o := fun p =>
    ⟨fun h => (empty p h).elim,fun ⟨_,a,ao,_⟩ => (empty a ao).elim⟩
  exact ⟨o,pre,dyadic_small_finite Z hw (fun p hp => (empty p hp).elim)
    (ZF.finite_empty_l pairs zf hw empty)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicPreimageFiniteUnion_d / dyadicPreimageFiniteUnion_m (w K W h L) in M using I :=
  ⟪(∀ X ∈ L, dyadicPreimageSmall_sat_l(w,K,W,h,X)) →
    ∀ U, Formula.satisfies_isUnion_iff(U,L) → dyadicPreimageSmall_sat_l(w,K,W,h,U)⟫

/-- Closure passes to ANY internally finite family, not only to an
externally finite list. -/
theorem dyadic_preimage_finite_union (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    {L U} (fin : Finite_d pairs w L) (union : M.IsUnionOf U L)
    (small : ∀ X, M.mem X L → DyadicPreimageSmall_d pairs w K W h X) :
    DyadicPreimageSmall_d pairs w K W h U := by
  let ρ := ((((Definable.nilEnv w).push w).push K).push W).push h
  let φ : UnarySchema 4 := {code := closedₛ dyadicPreimageFiniteUnion_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read L : φ.denote ρ L ↔ DyadicPreimageFiniteUnion_d pairs w K W h L :=
    readₛ dyadicPreimageFiniteUnion_sat_l pairs Z.1 (ρ.push L) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read L).mp (ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ L fin) small U union
  · intro o empty
    apply (read o).mpr
    intro _ U union
    exact dyadic_preimage_small_empty Z hw (fun x hx => by
      obtain ⟨X,Xo,_⟩ := (union x).mp hx
      exact empty X Xo)
  · intro L X L' _ ih ins
    apply (read L').mpr
    intro small U union
    obtainₛ V,hV := ⟪⋃L⟫
    have smallV := (read L).mp ih (fun Y YL => small Y ((ins Y).mpr (.inl YL))) V hV
    have smallX := small X ((ins X).mpr (.inr rfl))
    have union' : M.IsUnionOfTwo U V X := by
      intro y
      constructor
      · intro yu
        obtain ⟨Q,QL,yQ⟩ := (union y).mp yu
        rcases (ins Q).mp QL with h | rfl
        · exact .inl ((hV y).mpr ⟨Q,h,yQ⟩)
        · exact .inr yQ
      · intro k
        rcases k with vy | xy
        · obtain ⟨Q,QL,yQ⟩ := (hV y).mp vy
          exact (union y).mpr ⟨Q,(ins Q).mpr (.inl QL),yQ⟩
        · exact (union y).mpr ⟨X,(ins X).mpr (.inr rfl),xy⟩
    exact dyadic_preimage_small_union Z hw grid union' smallV smallX

/-- A row-injective map has small preimages of actual finite subsets
of ω, so it meets the finite-error part of the MAD ideal receiver. -/
theorem dyadic_preimage_small_finite (hw : M.IsOmega w) (map : M.IsSetFunctionFromTo pairs h W w)
    (inj : DyadicRowInjective_d M h)
    (fin : Finite_d pairs w X) : DyadicPreimageSmall_d pairs w K W h X := by
  obtain ⟨Y,hY⟩ := dyadic_preimage_exists Z W h X
  obtain ⟨L,hL,G,hG⟩ := fin
  refine ⟨Y,hY,dyadic_small_uniform Z hw hL (fun p hp => ((hY p).mp hp).1) (fun i k ik => ?_)⟩
  obtain ⟨R,hR⟩ := dyadic_section_exists Z Y i k
  -- Only rowwise injectivity of h is used; h can repeat values on
  -- different rows of the source grid.
  obtainₛ F,fn,read := ⟪a ∈ R ↦ z ∈ X | ∃ p, kpair_sat_l(p,i,a) ∧ entry_sat_l(p,z,h)⟫ using pairs
  case total =>
    intro a ha
    obtain ⟨_,p,py,pa⟩ := (hR a).mp ha
    obtain ⟨_,z,zx,pz⟩ := (hY p).mp py
    exact ⟨z,p,pa,pz⟩
  case unique =>
    rintro a _ z z' ⟨p,pa,pz⟩ ⟨q,qa,qz⟩
    have eq := kpair_unique_l M Z.1 pa qa
    subst q
    exact map.1.2 p z z' pz qz
  case bound =>
    rintro a z ar ⟨p,pa,pz⟩
    obtain ⟨_,q,qy,qa⟩ := (hR a).mp ar
    have eq := kpair_unique_l M Z.1 pa qa
    subst q
    obtain ⟨_,z',zx,pz'⟩ := (hY p).mp qy
    exact map.1.2 p z' z pz' pz ▸ zx
  have injection : M.IsSetInjective pairs F := by
    intro a b z az bz
    obtain ⟨_,p,pa,pz⟩ := (read a z).mp az
    obtain ⟨_,q,qb,qz⟩ := (read b z).mp bz
    exact inj i a b p q z pa qb pz qz
  exact ⟨R,hR,ZF.exists_compositionInjection zf pairs ⟨fn,injection⟩ hG⟩

/-- Exact generated-ideal receiver. Only the preimages of individual
MAD actors and the rowwise injection are hypotheses. All internally
finite subfamilies and internally finite errors are proved here. -/
theorem dyadic_reduction_of_actors (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (map : M.IsSetFunctionFromTo pairs h W w) (inj : DyadicRowInjective_d M h)
    (actors : ∀ a, M.mem a A → DyadicPreimageSmall_d pairs w K W h a) :
    DyadicReduction_d pairs w K W A h := by
  refine ⟨map,fun X small => ?_⟩
  obtain ⟨sub,L,la,fin,t,ht,bound⟩ := small
  obtainₛ U,hU := ⟪⋃L⟫
  have old := dyadic_preimage_finite_union Z hw grid fin hU (fun a ha => actors a (la a ha))
  obtain_dep ⟨s,succ,hs⟩ := hw.1.2 t ht
  have finite := dyadic_preimage_small_finite Z (K:=K) hw map inj
    (show Finite_d pairs w s from ⟨s,hs,CantorMass.refl Z s⟩)
  obtain_dep ⟨V,hV⟩ := KP.exists_unionOfTwo kp U s
  have all := dyadic_preimage_small_union Z hw grid hV old finite
  apply dyadic_preimage_small_down Z all
  intro x hx
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 ht (sub x hx) with eq | tx | xt
  · exact (hV x).mpr (.inr ((succ x).mpr (.inr (eq.symm ▸ fun _ => Iff.rfl))))
  · obtain ⟨a,al,xa⟩ := bound x hx tx
    exact (hV x).mpr (.inl ((hU x).mpr ⟨a,al,xa⟩))
  · exact (hV x).mpr (.inr ((succ x).mpr (.inl xt)))

/-- The actual model satisfaction equivalence for the printed sentence. -/
theorem fixed_dyadic_sentence_iff : M.SatisfiesSentence fixedDyadicAllMadSentence ↔
    ∃ w K W, M.IsOmega w ∧ DyadicGrid_d pairs w K W ∧
      ∀ A, MadFamily_d pairs w A → ∃ h, DyadicReduction_d pairs w K W A h := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro H
    let f := fun _ : FreeVarId => Classical.choice M.nonempty
    exact (dyadicAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mp (H f)
  · intro H f
    exact (dyadicAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr H

include Z in
/-- The fixed negative object sentence is used jointly with the
previously established no-measurable-inner-model object sentence. The
remaining forcing construction must actually supply its model. -/
theorem fixed_dyadic_joint_consistency_of_model (hn : M.SatisfiesSentence fixedDyadicAllMadSentence)
    (hl : M.SatisfiesSentence noTransitiveZfcInLSentence) :
    Consistent (fun s => ZFC s ∨ s = fixedDyadicAllMadSentence ∨ s = noTransitiveZfcInLSentence) :=
  joint_consistency_of_model Z fixedDyadicAllMadSentence hn hl

end Formalizations.MeetingMADNegativeInner
