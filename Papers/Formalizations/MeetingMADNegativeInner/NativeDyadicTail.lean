import Formalizations.MeetingMADNegativeInner.NativeDyadicTailSupport
import BinaryLevels

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/- The scaled mass of the finite prefix is at least d. All scaling is
actual finite cardinality: |P(j)| times the numerator, compared with
d times |P(n)|. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate ScaledPrefix_d / scaledPrefix_m (w f j d n) in M using I :=
  ⟪n ∈ w ∧ ∃ X P J A H, dyadicMassCode_sat_l(f,n,X) ∧
    Formula.satisfies_isPowerSet_iff(P,n) ∧ Formula.satisfies_isPowerSet_iff(J,j) ∧
    Formula.satisfies_isCartesianProduct_iff(A,d,P) ∧
    Formula.satisfies_isCartesianProduct_iff(H,J,X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,H)⟫

/- At every later finite prefix, the tail has scaled mass at most one,
that is, actual dyadic mass at most 1/2^j. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicTailSmall_d / dyadicTailSmall_m (w f j a) in M using I :=
  ⟪∀ n ∈ w, a ⊆ n →
    ∃ R P J H, dyadicTailCode_sat_l(f,a,n,R) ∧
      Formula.satisfies_isPowerSet_iff(P,n) ∧ Formula.satisfies_isPowerSet_iff(J,j) ∧
      Formula.satisfies_isCartesianProduct_iff(H,J,R) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(H,P)⟫

/-- A bounded dyadic sequence has genuinely small tails in every
internal finite dyadic precision, for every arbitrary ZFC model.
Proof is by native natural-number induction: if every tail failed,
each finite scaled lower bound could be increased by one. The
bounded original mass contradicts a successor coefficient. -/
theoremₛ dyadic_tail_small {w f j : M.Domain} (hw : M.IsOmega w)
    (budget : DyadicBudget_d pairs w f) (hj : M.mem j w) :
    ∃ a, M.mem a w ∧ DyadicTailSmall_d pairs w f j a := by
  classical
  apply Classical.byContradiction
  intro no
  have none (a : M.Domain) (ha : M.mem a w) (h : DyadicTailSmall_d pairs w f j a) : False := no ⟨a,ha,h⟩
  have fn := budget.1
  have bad (a : M.Domain) (ha : M.mem a w) :
      ∃ n, M.mem n w ∧ M.MemberSubset a n ∧
        ¬ ∃ R P J H, DyadicTailCode_d M f a n R ∧
          M.IsPowerSetOf P n ∧ M.IsPowerSetOf J j ∧
          M.IsCartesianProduct pairs H J R ∧ M.CardinalLessOrEqual pairs H P := by
    apply Classical.byContradiction
    intro h
    apply none a ha
    intro n hn sub
    exact Classical.byContradiction (fun hn' => h ⟨n,hn,sub,hn'⟩)
  have all : ∀ d, M.mem d w → ∃ n, ScaledPrefix_d pairs w f j d n := by
    apply hw.induction (fun d => ∃ n, ScaledPrefix_d pairs w f j d n)
    · obtainₛ D,r := ⟪d ∈ w | ∃ n, scaledPrefix_sat_l(w,f,j,d,n)⟫ using pairs
      exact ⟨D,r⟩
    · intro e empty
      obtain_dep ⟨n,_,hn⟩ := hw.1.1
      obtain_dep ⟨X,code⟩ := dyadic_mass_exists Z hw fn hn
      obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
      obtain_dep ⟨J,powJ⟩ := ZF.exists_powerSet zf j
      obtain_dep ⟨A,prodA⟩ := ZF.exists_cartesianProduct zf pairs e P
      obtain_dep ⟨H,prodH⟩ := ZF.exists_cartesianProduct zf pairs J X
      have bound : M.CardinalLessOrEqual pairs A H :=
        ZF.exists_inclusionInjection zf pairs (fun p hp => by
          obtain_dep ⟨a,ha,b,hb,code⟩ := (prodA p).mp hp
          exact (empty a ha).elim)
      exact ⟨n,hn,X,P,J,A,H,code,pow,powJ,prodA,prodH,bound⟩
    · intro d hd ih s hs
      obtain_dep ⟨a,ha,X,Pa,J,A,H,code,pa,pj,paD,px,hle⟩ := ih
      obtain_dep ⟨b,hb,sub,hbad⟩ := bad a ha
      obtain_dep ⟨Xb,codeb⟩ := dyadic_mass_exists Z hw fn hb
      obtain_dep ⟨E,R,early,tail,split⟩ := dyadic_early_tail_exists Z codeb
      have dis : ∀ p, M.mem p E → ¬ M.mem p R :=
        fun p hp hr => ((tail p).mp hr).2 ((early p).mp hp).2
      obtain_dep ⟨Pb,pb⟩ := ZF.exists_powerSet zf b
      obtain_dep ⟨G,gprod⟩ := ZF.exists_cartesianProduct zf pairs J R
      have big : M.CardinalLessOrEqual pairs Pb G := by
        rcases CantorMass.total Z Pb G with le | le
        · exact le
        · exact (hbad ⟨R,Pb,J,G,tail,pb,pj,gprod,le⟩).elim
      obtain_dep ⟨B,H',bprod,hprod,old'⟩ :=
        scaled_inflate Z hw ha hb sub pa pb code early paD px hle
      obtain_dep ⟨V,W,vprod,wprod,step⟩ :=
        scaled_successor_add Z hs split dis bprod hprod gprod old' big
      exact ⟨b,hb,Xb,Pb,J,V,W,codeb,pb,pj,vprod,wprod,step⟩
  obtain_dep ⟨_,K,hK,bound⟩ := budget
  obtain_dep ⟨J0,pJ0⟩ := ZF.exists_powerSet zf j
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs J0 K
  have finJ : Finite_d pairs w J0 :=
    ZF.finite_power_l zf pairs hw ⟨j,hj,CantorMass.refl Z j⟩ pJ0
  have finK : Finite_d pairs w K := ⟨K,hK,CantorMass.refl Z K⟩
  obtain_dep ⟨L,hL,DL⟩ := ZF.finite_product_l pairs zf hw finJ finK prodD
  obtain_dep ⟨d,hs,hd⟩ := hw.1.2 L hL
  obtain_dep ⟨n,hn,X,P,J,A,H,code,pow,pj,prodA,prodH,large⟩ := all d hd
  obtain_dep ⟨X0,P0,H0,code0,pow0,prod0,small⟩ := bound n hn
  have pe := Z.1.eq_of_same_members P P0 (fun x => (pow x).trans (pow0 x).symm)
  have je := Z.1.eq_of_same_members J J0 (fun x => (pj x).trans (pJ0 x).symm)
  have xe := Z.1.eq_of_same_members X X0 (fun x => (code x).trans (code0 x).symm)
  subst P0
  subst J0
  subst X0
  obtain_dep ⟨H1,prod1⟩ := ZF.exists_cartesianProduct zf pairs J H0
  obtain_dep ⟨H2,prod2⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H3,prod3⟩ := ZF.exists_cartesianProduct zf pairs L P
  have le : M.CardinalLessOrEqual pairs A H3 := CantorMass.trans Z large
    (CantorMass.trans Z (CantorMass.product Z prodH prod1 (CantorMass.refl Z J) small)
      (CantorMass.trans Z (CantorMass.unassoc Z prodD prod2 prod0 prod1)
        (CantorMass.product Z prod2 prod3 DL (CantorMass.refl Z P))))
  have finP : Finite_d pairs w P :=
    ZF.finite_power_l zf pairs hw ⟨n,hn,CantorMass.refl Z n⟩ pow
  obtainₛ e,empty := ⟪∅[M]⟫
  have eP : M.mem e P := (pow e).mpr (fun x hx => (empty x hx).elim)
  have dL := CantorMass.divide_right Z hw (A := d) (I := P) ⟨d,hd,CantorMass.refl Z d⟩
    finP eP prodA prod3 le
  exact (ZF.finite_ordinal_not_le_l pairs zf hw d hd L hs.predecessor_mem dL)

end Formalizations.MeetingMADNegativeInner

