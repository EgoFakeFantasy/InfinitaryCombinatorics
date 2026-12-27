import MadIdealRows
import MadPositive

/-!
# Genuine model-internal positivity for an arbitrary infinite MAD family

All witnesses below are objects of the given model, including its
internally finite subfamilies and its own natural-number cutoffs. No
external standardness or transitivity of the model is used.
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
set_predicate Positive_d / positive_m (w A X) in M using I :=
  ⟪X ⊆ w ∧ ¬ Mad.idealSmall_sat_l(w,A,X)⟫

variable (M : Structure.{u}) in
set_predicate Support_d / support_m (w A X H) in M :=
  ⟪∀ a, a ∈ H ↔ a ∈ A ∧ meetsInf_sat_l(w,X,a)⟫

variable {w A X H : M.Domain}

/-- The literal internally finite ideal support is equivalent to
smallness. The support is the actual set of all old actors meeting
the tested real infinitely often. -/
theoremₛ ideal_small_iff_finite_support (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (sub : M.MemberSubset X w)
    (sup : Support_d M w A X H) :
    Mad.IdealSmall_d pairs w A X ↔ Finite_d pairs w H := by
  constructor
  · intro small
    obtain_dep ⟨_,L,la,⟨n,hn,size⟩,t,ht,cover⟩ := small
    have hl : M.MemberSubset H L := by
      intro a ha
      have old := ((sup a).mp ha).1
      have hit := ((sup a).mp ha).2
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨Y,inter⟩ := KP.intersection_exists_d kp X a
      have big : InfiniteReal_d M w Y := by
        refine ⟨fun m hm => sub m ((inter m).mp hm).1,?_⟩
        intro i hi
        obtain_dep ⟨m,mx,ma,im⟩ := hit i hi
        exact ⟨m,(inter m).mpr ⟨mx,ma⟩,im⟩
      obtain_dep ⟨m,my,tm,out⟩ := Mad.escape_tail Z hw big hn size (by
        intro b hb meets
        have ab : ¬ MeetsInf_d M w a b := fun h => no ((fam.2.2.1 a old b (la b hb) h).symm ▸ hb)
        apply ab
        intro i hi
        obtain_dep ⟨y,yy,yb,iy⟩ := meets i hi
        exact ⟨y,((inter y).mp yy).2,yb,iy⟩) ht
      obtain_dep ⟨b,hb,mb⟩ := cover m ((inter m).mp my).1 tm
      exact out b hb mb
    exact ZF.finite_subset_l pairs zf ⟨n,hn,size⟩ hl
  intro fin
  obtainₛ R,cut := ⟪m ∈ X | ∀ a ∈ H, ¬ m ∈ a⟫
  have rw : M.MemberSubset R w := fun m hm => sub m ((cut m).mp hm).1
  have no : ¬ InfiniteReal_d M w R := by
    intro inf
    obtain_dep ⟨a,ha,hit⟩ := fam.2.2.2 R inf
    have meet : MeetsInf_d M w X a := by
      intro i hi
      obtain_dep ⟨m,mr,ma,im⟩ := hit i hi
      exact ⟨m,((cut m).mp mr).1,ma,im⟩
    have ah := (sup a).mpr ⟨ha,meet⟩
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨m,mr,ma,_⟩ := hit o ho
    exact ((cut m).mp mr).2 a ah ma
  have bad : ¬ ∀ i, M.mem i w → ∃ m, M.mem m R ∧ M.mem i m :=
    fun inf => no ⟨rw,inf⟩
  obtain_dep ⟨t,nt⟩ := Classical.not_forall.mp bad
  obtain_dep ⟨ht,notail⟩ := Classical.not_imp.mp nt
  refine ⟨sub,H,fun a ha => ((sup a).mp ha).1,fin,t,ht,?_⟩
  intro m mx tm
  apply Classical.byContradiction
  intro h
  apply notail
  exact ⟨m,(cut m).mpr ⟨mx,fun a ha ma => h ⟨a,ha,ma⟩⟩,tm⟩

/-- Positivity is equivalent to the existence of a genuinely internally
infinite support of old actors. The support cannot be replaced by a
merely external infinite family. -/
theoremₛ positive_support (hw : M.IsOmega w) (fam : MadFamily_d pairs w A)
    (sub : M.MemberSubset X w) :
    ∃ H, Support_d M w A X H ∧ (Positive_d pairs w A X ↔ ¬ Finite_d pairs w H) := by
  obtainₛ H,law := ⟪a ∈ A | meetsInf_sat_l(w,X,a)⟫
  have hs : Support_d M w A X H := law
  refine ⟨H,hs,?_⟩
  exact ⟨fun h fin => h.2 ((ideal_small_iff_finite_support Z hw fam sub hs).mpr fin),
    fun h => ⟨sub,fun small => h ((ideal_small_iff_finite_support Z hw fam sub hs).mp small)⟩⟩

#print axioms ideal_small_iff_finite_support
#print axioms positive_support
end Formalizations.MeetingMADNegativeInner
