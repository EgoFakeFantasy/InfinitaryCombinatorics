import Formalizations.MeetingMADNegativeInner.NativeDyadicReciprocalEquiv
import YesMetaZFC.SetTheory.Card.FiniteImage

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
set_predicate ReciprocalRekey_d / reciprocalRekey_m (e q v) in M :=
  ⟪∃ y t x, kpair_sat_l(q,y,t) ∧ entry_sat_l(x,y,e) ∧ kpair_sat_l(v,x,t)⟫

/-- Relabel the first coordinate of every finite test token through an
actual bijection. The chosen relation is internal and equinumerous to
the original, and every local section is literally unchanged. -/
theoremₛ reciprocal_rekey {U V e Q Y : M.Domain}
    (bij : M.IsSetBijectionFromTo pairs e U V)
    (sub : M.MemberSubset Y V)
    (keys : ∀ q, M.mem q Q → ∃ y, M.mem y Y ∧ ∃ t, KPair_d M q y t) :
    ∃ Q', M.Equinumerous pairs Q Q' ∧
      (∀ q, M.mem q Q' → ∃ x y t, Entry_d M x y e ∧ M.mem y Y ∧ KPair_d M q x t) ∧
      ∀ x y t, Entry_d M x y e → (Entry_d M y t Q ↔ Entry_d M x t Q') := by
  let ρ := (Definable.nilEnv e).push e
  let φ : BinarySchema 1 := {code := closedₛ reciprocalRekey_m (.bound 2) (.bound 1) .newest}
  have read q v : φ.denote ρ q v ↔ ReciprocalRekey_d M e q v :=
    readₛ reciprocalRekey_sat_l M Z.1 ((ρ.push q).push v) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,f,fn,book⟩ := ZFC.collect_choice_l pairs Z φ ρ Q (by
    intro q hq
    obtain_dep ⟨y,yY,t,qt⟩ := keys q hq
    obtain_dep ⟨x,xU,xy⟩ := bij.2 y (sub y yY)
    obtain_dep ⟨v,xt⟩ := pairs.total x t
    exact ⟨v,(read q v).mpr ⟨y,t,x,qt,xy,xt⟩⟩)
  obtain_dep ⟨Q',ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have fQ : M.IsSetFunctionFromTo pairs f Q Q' := ⟨fn.1,fn.2.1,fun q hq => by
    obtain_dep ⟨v,qv⟩ := (fn.2.1 q).mp hq
    exact ⟨v,(ran v).mpr ⟨q,qv⟩,qv⟩⟩
  have inj : M.IsSetInjective pairs f := by
    intro q q' v qv q'v
    obtain_dep ⟨y,t,x,qt,xy,xt⟩ := (read q v).mp (book q v qv)
    obtain_dep ⟨y',t',x',qt',xy',xt'⟩ := (read q' v).mp (book q' v q'v)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xt xt'
    have e := bij.1.1.1.2 x y y' xy xy'
    subst y'
    exact kpair_unique_l M Z.1 qt qt'
  have sur : M.IsSetSurjectiveOnto pairs f Q Q' := fun v hv => by
    obtain_dep ⟨q,qv⟩ := (ran v).mp hv
    exact ⟨q,fQ.input_mem_of_pairMember qv,qv⟩
  refine ⟨Q',⟨f,⟨fQ,inj⟩,sur⟩,?_,?_⟩
  · intro v vQ
    obtain_dep ⟨q,qv⟩ := (ran v).mp vQ
    obtain_dep ⟨y,t,x,qt,xy,xt⟩ := (read q v).mp (book q v qv)
    obtain_dep ⟨y',y'Y,t',qt'⟩ := keys q (fQ.input_mem_of_pairMember qv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
    exact ⟨x,y,t,xy,y'Y,xt⟩
  · intro x y t xy
    constructor
    · rintro ⟨q,qt,qQ⟩
      obtain_dep ⟨v,vQ,qv⟩ := fQ.2.2 q qQ
      obtain_dep ⟨y',t',x',qt',xy',xt'⟩ := (read q v).mp (book q v qv)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
      have e := bij.1.2 x x' y xy xy'
      subst x'
      exact ⟨v,xt',vQ⟩
    · rintro ⟨v,xt,vQ⟩
      obtain_dep ⟨q,qv⟩ := (ran v).mp vQ
      obtain_dep ⟨y',t',x',qt',xy',xt'⟩ := (read q v).mp (book q v qv)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xt xt'
      have e := bij.1.1.1.2 x y y' xy xy'
      subst y'
      exact ⟨q,qt',fQ.input_mem_of_pairMember qv⟩

/-- Exact reciprocal summability transports through an actual
bijection of the carriers with unchanged denominator values. -/
theoremₛ reciprocal_small_relabel {w U V e X Y f g : M.Domain}
    (_hw : M.IsOmega w) (bij : M.IsSetBijectionFromTo pairs e U V)
    (_xu : M.MemberSubset X U) (yv : M.MemberSubset Y V)
    (image : ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ Entry_d M x y e)
    (agree : ∀ x y C, Entry_d M x y e → (Entry_d M x C f ↔ Entry_d M y C g))
    (small : ReciprocalSmall_d pairs w X f) : ReciprocalSmall_d pairs w Y g := by
  obtain_dep ⟨m,mw,bound⟩ := small
  obtain_dep ⟨e',eb,inv⟩ := ZF.exists_inverseBijectionWithPairs zf pairs bij
  refine ⟨m,mw,?_⟩
  intro Y₀ D Q Y₀Y test
  have Y₀V : M.MemberSubset Y₀ V := fun y hy => yv y (Y₀Y y hy)
  obtain_dep ⟨X₀,xLaw,eq⟩ := image_subset_bijection Z eb Y₀V
  have X₀X : M.MemberSubset X₀ X := by
    intro x hx
    obtain_dep ⟨_,y,yY,yx⟩ := (xLaw x).mp hx
    obtain_dep ⟨x',xX,xy⟩ := (image y).mp (Y₀Y y yY)
    exact (bij.1.2 x' x y xy ((inv y x).mp yx)) ▸ xX
  have xf : Finite_d pairs w X₀ := by
    obtain_dep ⟨f,fb⟩ := eq.symm zf pairs
    obtain_dep ⟨k,kw,h⟩ := test.1
    exact ⟨k,kw,CantorMass.trans Z ⟨f,fb.1⟩ h⟩
  obtain_dep ⟨Q',qe,qkeys,qun⟩ := reciprocal_rekey Z bij Y₀V test.2.2.2.1
  have q'f : Finite_d pairs w Q' := by
    obtain_dep ⟨f,fb⟩ := qe.symm zf pairs
    obtain_dep ⟨k,kw,h⟩ := test.2.2.1
    exact ⟨k,kw,CantorMass.trans Z ⟨f,fb.1⟩ h⟩
  have test' : ReciprocalTest_d pairs w X₀ f D Q' := by
    refine ⟨xf,test.2.1,q'f,?_,?_⟩
    · intro q hq
      obtain_dep ⟨x,y,t,xy,yY,qt⟩ := qkeys q hq
      exact ⟨x,(xLaw x).mpr ⟨bij.1.1.input_mem_of_pairMember xy,y,yY,(inv y x).mpr xy⟩,t,qt⟩
    · intro x hx
      obtain_dep ⟨_,y,yY,yx⟩ := (xLaw x).mp hx
      have xy := (inv y x).mp yx
      obtain_dep ⟨T,C,R,sec,yC,prod,le⟩ := test.2.2.2.2 y yY
      exact ⟨T,C,R,fun t => (sec t).trans (qun x y t xy),(agree x y C xy).mpr yC,prod,le⟩
  obtain_dep ⟨R,rprod,le⟩ := bound X₀ D Q' X₀X test'
  obtain_dep ⟨u,ub⟩ := qe
  exact ⟨R,rprod,CantorMass.trans Z ⟨u,ub.1⟩ le⟩

#print axioms reciprocal_rekey
#print axioms reciprocal_small_relabel
end Formalizations.MeetingMADNegativeInner
