import PromiseFilter
import AntiHigh

/-! Rank the promises of any internal sequence with a common stem and a finite bound. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Piece_d / piece_m (m s p) in M using I :=
  ⟪∃ F, kpair_sat_l(p,s,F) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,m)⟫

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Assign_d / assign_m (J s m k r) in M using I :=
  ⟪∃ p F, entry_sat_l(k,p,J) ∧ kpair_sat_l(p,s,F) ∧
    Formula.satisfies_isInjectionFromTo_iff(r,F,m)⟫

/-- L(k) assigns distinct ranks below m to the promises in J(k).
Neither the cardinal of the side nor the assignment needs to be constant. -/
structure Ranked (I : kpair_convention_l.Interpretation M) (C : BinarySchema 1)
    (w A m s J L : M.Domain) : Prop where
  unique : ∀ k r u, Entry_d M k r L → Entry_d M k u L → r = u
  row : ∀ k, M.mem k w → ∃ p, M.mem p A ∧ Entry_d M k p J ∧ ∃ F r,
    KPair_d M p s F ∧ Admits (M := M) C w s F ∧ Entry_d M k r L ∧
    M.IsSetInjectionFromTo I r F m

theoremₛ rank (pos : Order_d C R pairs w A T b)
    (sub : M.MemberSubset X A) (piece : ∀ p, M.mem p X → Piece_d pairs m s p)
    (fn : M.IsSetFunctionFromTo pairs J w X) :
    ∃ L, Ranked pairs C w A m s J L := by
  obtain_dep ⟨_,⟨_,_,P,_,_,_,_,pow,prod⟩,mem,_⟩ := pos
  obtainₛ W,sq := ⟪P × m⟫ using pairs
  obtainₛ Y,py := ⟪𝒫(W)⟫
  let ρ := (((Definable.nilEnv w).push J).push s).push m
  let φ : BinarySchema 3 := {
    code := closedₛ assign_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k r : φ.denote ρ k r ↔ Assign_d pairs J s m k r :=
    readₛ assign_sat_l pairs Z.1 ((ρ.push k).push r)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L,fl,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Y) (by
    intro k hk
    obtain_dep ⟨p,hp,e⟩ := fn.2.2 k hk
    obtain_dep ⟨F,ps,r,inj⟩ := piece p hp
    obtain_dep ⟨t,_,G,hG,pt⟩ := (prod p).mp ((mem p).mp (sub p hp)).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
    refine ⟨r,(py r).mpr ?_,(rel k r).mpr ⟨p,F,e,ps,inj⟩⟩
    intro v hv
    obtain_dep ⟨f,a,fa⟩ := inj.1.1.1 v hv
    have edge : Entry_d M f a r := ⟨v,fa,hv⟩
    exact (sq v).mpr ⟨f,(pow F).mp hG f (inj.1.input_mem_of_pairMember edge),
      a,inj.1.output_mem_of_pairMember edge,fa⟩)
  refine ⟨L,fl.1.2,fun k hk => ?_⟩
  obtain_dep ⟨r,_,kr⟩ := fl.2.2 k hk
  obtain_dep ⟨p,F,e,ps,inj⟩ := (rel k r).mp (law k r kr)
  have hp := sub p (fn.output_mem_of_pairMember e)
  obtain_dep ⟨t,G,pt,ok⟩ := ((mem p).mp hp).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
  exact ⟨p,hp,e,F,r,ps,ok,kr,inj⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
