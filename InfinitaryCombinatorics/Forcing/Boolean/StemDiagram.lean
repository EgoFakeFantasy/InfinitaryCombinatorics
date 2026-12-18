import InfinitaryCombinatorics.Forcing.Boolean.CichonDiagram
import InfinitaryCombinatorics.Forcing.Boolean.StemWidths
import InfinitaryCombinatorics.Forcing.Boolean.PerfectCategory
import StemNullCover

/-! The two Cichoń diagrams of the three finite support stem iterations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable BaireCategory

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

/-- The common table. Only add(ℳ) and 𝔟 depend on the choice of m.
The localization assertion ranges over all growing widths in the extension. -/
set_predicate StemChart_d / stemChart_m (w k c P m) in M using I :=
  ⟪(∃ S N, diagramValues_sat_l(w,P,c,S,N,k,k,c,c,m,c,c,c,m,c)) ∧ lowLocalization_sat_l(w,k)⟫

set_predicate MixedDiagram_d / mixedDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ StemChart_d(w,k,c,P,k)⟫

set_predicate HechlerDiagram_d / hechlerDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ StemChart_d(w,k,c,P,c)⟫
end

def mixedDiagram : Sentence := ⟨mixedDiagram_m,mixedDiagram_m_freeClosed⟩
def hechlerDiagram : Sentence := ⟨hechlerDiagram_m,hechlerDiagram_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

theoremₛ centered_cov {w k P} (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (py : M.IsPowerSetOf P w) (η : Env M 0)
    (sat : Formula.satisfies η Centered.coverOne.formula) : CantorMass.Cov_d pairs w P k := by
  obtain_dep ⟨v,j,Q,hv,first,pq,cv⟩ := (Centered.coverOne_sat_l pairs Z.1 η).mp sat
  obtain ⟨rfl,rfl⟩ := WeakBounding.same_first Z hw one hv first
  have eq := Z.1.eq_of_same_members Q P (fun x => (pq x).trans (py x).symm)
  subst Q
  exact cv

theoremₛ small_add_null {w k P a v n l} (hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs k w) (py : M.IsPowerSetOf P w)
    (nulls : CantorMass.Spectrum_d pairs w P a v n l) (wa : M.mem w a)
    (cover : CantorMass.Cov_d pairs w P k) : a = k := by
  have eq := ((CantorMass.cov_iff pairs).mp nulls.2.1).unique Z
    ((CantorMass.cov_iff pairs).mp cover)
  subst v
  exact (CantorMass.inequalities Z hw py nulls).1.resolve_right fun lt =>
    ZF.cardinal_not_le_member_l pairs (ZFC.models_zf_l Z) nulls.1.1 wa
      ((one.2 a (one.1.mem lt)).mp lt)

/-- The low null cover forces additivity down. Large category covering
pushes null uniformity up via the difference relation, and 𝔡 gives
the lower bound for cofinality. -/
theoremₛ stem_chart {w k c P S N m} (base : BaseValues_d pairs w k c P)
    (cat : BaireCategory.Spectrum_d pairs w S N m c c c)
    (bn : UnbLeast_d pairs w m) (dn : DomLeast_d pairs w c)
    (η : Env M 0) (cov : Formula.satisfies η Centered.coverOne.formula) :
    StemChart_d pairs w k c P m := by
  obtain ⟨hw,one,_,py,cont⟩ := base
  obtain_dep ⟨a,v,n,l,nulls,wa,_,dl,lc⟩ :=
    null_spectrum Z hw py cont (bound_at Z hw bn) (dom_at Z hw dn)
  have eq := small_add_null Z hw one py nulls wa (centered_cov Z hw one py η cov)
  have eq' := equal_between Z cont.1.1 dl lc
  subst a l
  obtain ⟨ub,dom,_⟩ := difference_values Z hw cat.1 cat.2.2.2.1 cat.2.2.1
  have lo := (null_cross Z hw py nulls ub dom).2
  have eq := equal_between Z cont.1.1 lo (CantorMass.inequalities Z hw py nulls).2.2.2
  subst n
  exact ⟨⟨S,N,py,cont,⟨nulls.1,centered_cov Z hw one py η cov,nulls.2.2⟩,cat,bn,dn⟩,
    fun _ grow => (null_loc_iff Z hw py grow k).1.mp nulls.1⟩

theoremₛ mixed_diagram (η : Env M 0) (prior : Formula.satisfies η combined.formula)
    (cov : Formula.satisfies η Centered.coverOne.formula) :
    Formula.satisfies η mixedDiagram.formula := by
  obtain ⟨left,right⟩ := (joint_iff η Stem.tightModel four).mp prior
  obtain_dep ⟨w,k,c,P,base,_,_,_,_,bn,dn,_⟩ := (Stem.tightModel_sat_l pairs Z.1 η).mp left
  obtain_dep ⟨v,j,d,Q,S,N,prev,cat⟩ := (four_sat_l pairs Z.1 η).mp right
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base prev
  exact (mixedDiagram_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,stem_chart Z base cat bn dn η cov⟩

theoremₛ hechler_diagram (η : Env M 0)
    (prior : Formula.satisfies η (joint largeTwo allLarge).formula)
    (cov : Formula.satisfies η Centered.coverOne.formula) :
    Formula.satisfies η hechlerDiagram.formula := by
  obtain ⟨left,right⟩ := (joint_iff η largeTwo allLarge).mp prior
  obtain_dep ⟨w,k,c,P,hd,next,bn,_⟩ := (largeTwo_sat_l pairs Z.1 η).mp left
  obtain_dep ⟨v,j,d,Q,S,N,prev,cat⟩ := (allLarge_sat_l pairs Z.1 η).mp right
  have base := to_base Z hd next
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base prev
  exact (hechlerDiagram_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,stem_chart Z base cat
    (read_bound Z hd.1 bn) (read_dom Z hd.1 hd.2.2.2.2.2) η cov⟩
end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
