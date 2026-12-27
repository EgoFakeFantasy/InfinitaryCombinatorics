import Formalizations.MeetingMADNegativeInner.RelativeConsistencySource
import YesMetaZFC.SetTheory.Ideal.ClubFiltration
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PairCode_d / pairCode_m (g x y z) in M using I :=
  ⟪∃ p, kpair_sat_l(p,x,y) ∧ Formula.satisfies_orderedPairMem_iff(p,z,g)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PairBound_d / pairBound_m (g i j) in M using I :=
  ⟪(∀ x ∈ i, ∀ y ∈ i, ∀ z, PairCode_d(g,x,y,z) → z ∈ j) ∧
    ∀ x y, PairCode_d(g,x,y,i) → x ∈ j ∧ y ∈ j⟫

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem pairCode_total {κ P g x y : M.Domain}
    (prod : M.IsCartesianProduct I P κ κ)
    (fn : M.IsSetInjectionFromTo I g P κ)
    (hx : M.mem x κ) (hy : M.mem y κ) :
    ∃ z, M.mem z κ ∧ PairCode_d I g x y z := by
  obtain ⟨p,hp⟩ := (I).total x y
  have pin := (prod p).mpr ⟨x,hx,y,hy,hp⟩
  obtain ⟨z,hz,hpz⟩ := fn.1.2.2 p pin
  exact ⟨z,hz,p,hp,hpz⟩

theorem pairCode_unique {κ P g x y z z' : M.Domain}
    (fn : M.IsSetInjectionFromTo I g P κ)
    (h : PairCode_d I g x y z) (h' : PairCode_d I g x y z') : z = z' := by
  obtain ⟨p,hp,hpz⟩ := h
  obtain ⟨q,hq,hqz⟩ := h'
  have eq := (I).unique hp hq
  subst q
  exact fn.1.1.2 p z z' hpz hqz

theorem pairCode_injective {κ P g x y x' y' z : M.Domain}
    (fn : M.IsSetInjectionFromTo I g P κ)
    (h : PairCode_d I g x y z) (h' : PairCode_d I g x' y' z) : x = x' ∧ y = y' := by
  obtain ⟨p,hp,hpz⟩ := h
  obtain ⟨q,hq,hqz⟩ := h'
  have eq := fn.2 p q z hpz hqz
  subst q
  exact kpair_injective_l M hp hq

theorem pairCode_coordinates {κ P g x y z : M.Domain}
    (prod : M.IsCartesianProduct I P κ κ)
    (fn : M.IsSetInjectionFromTo I g P κ)
    (h : PairCode_d I g x y z) :
    M.mem x κ ∧ M.mem y κ ∧ M.mem z κ := by
  obtain ⟨p,hp,hpz⟩ := h
  obtain ⟨a,ha,b,hb,hab⟩ := (prod p).mp (fn.1.input_mem_of_pairMember hpz)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hab
  exact ⟨ha,hb,fn.1.output_mem_of_pairMember hpz⟩

/-- The square of any bounded ordinal has an actual bound below the regular
uncountable cardinal, using ordinary infinite-cardinal multiplication. -/
theorem pair_square_small {om κ i A : M.Domain}
    (hw : M.IsOmega om) (wk : M.mem om κ)
    (reg : M.IsRegularCardinal I κ)
    (hi : M.mem i κ) (sq : M.IsCartesianProduct I A i i) :
    ∃ mu, M.mem mu κ ∧ M.CardinalLessOrEqual I A mu := by
  obtain ⟨mu,hmu,inf,⟨f,hf⟩,_⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wk hi hi
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct Z I mu mu
  obtain ⟨j,hj⟩ := ZF.exists_cartesianProductInjection Z I sq hP hf hf
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection Z I mu
  have cap := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨inf.1,id,hid⟩ hP (ZF.infiniteCardinal_selfMultiplication Z I hw
      (ZF.omega_cardinal_l I Z hw) inf)
  obtain ⟨h,hh⟩ := cap
  exact ⟨mu,hmu,ZF.exists_compositionInjection Z I hj hh⟩

/-- Actual closed ordinal cuts for any injective pair code on κ. -/
theorem pairCode_club {om κ P g : M.Domain}
    (hw : M.IsOmega om) (wk : M.mem om κ)
    (reg : M.IsRegularCardinal I κ)
    (prod : M.IsCartesianProduct I P κ κ)
    (fn : M.IsSetInjectionFromTo I g P κ) :
    ∃ D, Oc_club_d κ D ∧
      ∀ α, M.mem α D → M.IsLimitOrdinal α ∧
        ∀ x y z, PairCode_d I g x y z →
          (M.mem z α ↔ M.mem x α ∧ M.mem y α) := by
  have ko := reg.isCardinal.1
  have up {x y : M.Domain} (hx : M.mem x κ) (hy : M.mem y κ) :
      ∃ j, M.mem j κ ∧ M.mem x j ∧ M.mem y j := by
    rcases ko.compare_eq_l Z.1 hx hy with eq | h | h
    · subst y
      obtain ⟨j,jk,xj⟩ := reg.isLimitOrdinal.2.2 x hx
      exact ⟨j,jk,xj,xj⟩
    · obtain ⟨j,jk,yj⟩ := reg.isLimitOrdinal.2.2 y hy
      exact ⟨j,jk,(ko.mem jk).transitive y yj x h,yj⟩
    · obtain ⟨j,jk,xj⟩ := reg.isLimitOrdinal.2.2 x hx
      exact ⟨j,jk,xj,(ko.mem jk).transitive x xj y h⟩
  let ψ : BinarySchema 1 := {code := closedₛ Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2)}
  let η : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  have read p z : ψ.denote η p z ↔ M.PairMember I p z g := by
    simp only [ψ,schema_read,Formula.satisfies_orderedPairMem_iff I]
    rfl
  have forward (i : M.Domain) (hi : M.mem i κ) :
      ∃ a, M.mem a κ ∧ ∀ x y z, M.mem x i → M.mem y i →
        PairCode_d I g x y z → M.mem z a := by
    obtain ⟨A,sq⟩ := ZF.exists_cartesianProduct Z I i i
    have sub : M.MemberSubset A P := by
      intro p hp
      obtain ⟨x,hx,y,hy,hp'⟩ := (sq p).mp hp
      exact (prod p).mpr ⟨x,ko.transitive i hi x hx,y,ko.transitive i hi y hy,hp'⟩
    obtain ⟨F,fF,rule⟩ := ZFC.uniformize_formula_l I C ψ η
      (X := A) (Y := κ) (fun p hp => by
        obtain ⟨z,hz,hpz⟩ := fn.1.2.2 p (sub p hp)
        exact ⟨z,hz,(read p z).mpr hpz⟩)
    obtain ⟨mu,hmu,small⟩ := pair_square_small C hw wk reg hi sq
    obtain ⟨a,ha,bound⟩ := ZF.ord_range_bound_l I Z reg hmu small fF
    refine ⟨a,ha,fun x y z hx hy h => ?_⟩
    obtain ⟨p,hp,hpz⟩ := h
    obtain ⟨z',hz',pF⟩ := bound.2.2 p ((sq p).mpr ⟨x,hx,y,hy,hp⟩)
    have eq := fn.1.1.2 p z z' hpz ((read p z').mp (rule p z' pF))
    exact eq.symm ▸ hz'
  have back (i : M.Domain) (hi : M.mem i κ) :
      ∃ b, M.mem b κ ∧ ∀ x y, PairCode_d I g x y i → M.mem x b ∧ M.mem y b := by
    by_cases yes : ∃ x y, PairCode_d I g x y i
    · obtain ⟨x,y,h⟩ := yes
      have ⟨hx,hy,_⟩ := pairCode_coordinates C prod fn h
      obtain ⟨b,hb,hxb,hyb⟩ := up hx hy
      exact ⟨b,hb,fun u v huv => by
        obtain ⟨rfl,rfl⟩ := pairCode_injective C fn huv h
        exact ⟨hxb,hyb⟩⟩
    · exact ⟨i,hi,fun x y h => (yes ⟨x,y,h⟩).elim⟩
  let φ : BinarySchema 1 := {code := closedₛ pairBound_m (.bound 2) (.bound 1) .newest}
  have sat i j : φ.denote η i j ↔ PairBound_d I g i j := by
    simp only [φ,schema_read,pairBound_sat_l I Z.1]
    rfl
  obtain ⟨H,hH,hr⟩ := ZFC.uniformize_formula_l I C φ η (X := κ) (Y := κ) (fun i hi => by
    obtain ⟨a,ak,ha⟩ := forward i hi
    obtain ⟨b,bk,hb⟩ := back i hi
    obtain ⟨j,jk,aj,bj⟩ := up ak bk
    exact ⟨j,jk,(sat i j).mpr ⟨fun x hx y hy z h =>
      (ko.mem jk).transitive a aj z (ha x y z hx hy h),
      fun x y h => ⟨(ko.mem jk).transitive b bj x (hb x y h).1,
        (ko.mem jk).transitive b bj y (hb x y h).2⟩⟩⟩)
  obtain ⟨D,club,view⟩ := oc_fn_club_l I Z hw wk reg (fn0_of_function_l K hH)
  refine ⟨D,club,fun α hα => ?_⟩
  obtain ⟨ak,lim,cl⟩ := (view α).mp hα
  have cut (i : M.Domain) (hi : M.mem i α) :
      ∃ j, M.mem j α ∧ PairBound_d I g i j := by
    obtain ⟨j,_,ij⟩ := hH.2.2 i (ko.transitive α ak i hi)
    exact ⟨j,cl i j hi ij,(sat i j).mp (hr i j ij)⟩
  refine ⟨lim,fun x y z hz => ⟨fun hz' => ?_,fun ⟨hx,hy⟩ => ?_⟩⟩
  · obtain ⟨j,jα,hj⟩ := cut z hz'
    exact ⟨lim.1.transitive j jα x (hj.2 x y hz).1,
      lim.1.transitive j jα y (hj.2 x y hz).2⟩
  · have up' : ∃ i, M.mem i α ∧ M.mem x i ∧ M.mem y i := by
      rcases lim.1.compare_eq_l Z.1 hx hy with eq | h | h
      · subst y
        obtain ⟨i,ia,xi⟩ := lim.2.2 x hx
        exact ⟨i,ia,xi,xi⟩
      · obtain ⟨i,ia,yi⟩ := lim.2.2 y hy
        exact ⟨i,ia,(lim.1.mem ia).transitive y yi x h,yi⟩
      · obtain ⟨i,ia,xi⟩ := lim.2.2 x hx
        exact ⟨i,ia,xi,(lim.1.mem ia).transitive x xi y h⟩
    obtain ⟨i,ia,xi,yi⟩ := up'
    obtain ⟨j,ja,hj⟩ := cut i ia
    exact lim.1.transitive j ja z (hj.1 x xi y yi z hz)

/-- The needed fixed pair injection and actual club exist in each internal
regular uncountable cardinal. -/
theorem exists_pairCode_club {om κ : M.Domain}
    (hw : M.IsOmega om) (wk : M.mem om κ)
    (reg : M.IsRegularCardinal I κ) :
    ∃ P g D, M.IsCartesianProduct I P κ κ ∧ M.IsSetInjectionFromTo I g P κ ∧
      Oc_club_d κ D ∧ ∀ α, M.mem α D → M.IsLimitOrdinal α ∧
        ∀ x y z, PairCode_d I g x y z → (M.mem z α ↔ M.mem x α ∧ M.mem y α) := by
  have inf : M.IsInfiniteCardinal I om κ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive om wk)⟩
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct Z I κ κ
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection Z I κ
  obtain ⟨g,hg⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨reg.isCardinal,id,hid⟩ hP (ZF.infiniteCardinal_selfMultiplication Z I hw
      (ZF.omega_cardinal_l I Z hw) inf)
  obtain ⟨D,hD,rule⟩ := pairCode_club C hw wk reg hP hg
  exact ⟨P,g,D,hP,hg,hD,rule⟩

#print axioms exists_pairCode_club

end

end Formalizations.MeetingMADNegativeInner

