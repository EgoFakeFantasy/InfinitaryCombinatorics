import Formalizations.MeetingMADNegativeInner.SlalomFinite

/-! Each finite prefix and output digit has one actual homogeneous
reservoir for the residual raw sets of a fixed internally finite arity. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate TableValue_d / tableValue_m (C p j v) in M :=
  ⟪∃ z, kpair_sat_l(z,p,j) ∧ entry_sat_l(z,v,C)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SliceGood_d / sliceGood_m (w T C A j H v) in M using I :=
  ⟪∀ p, p ⊆ w → Formula.satisfies_equinumerous_iff(T,p) → A ⊆ p →
    (∀ y ∈ p, y ∉ A → y ∈ H) → TableValue_d(C,p,j,v)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SliceChoice_d / sliceChoice_m (w T C d e) in M using I :=
  ⟪∃ A j H v, kpair_sat_l(d,A,j) ∧ kpair_sat_l(e,H,v) ∧ SliceGood_d(w,T,C,A,j,H,v)⟫

variable (M : Structure.{u}) in
set_predicate SelectedSlice_d / selectedSlice_m (F A j H v) in M :=
  ⟪∃ d e, kpair_sat_l(d,A,j) ∧ entry_sat_l(d,e,F) ∧ kpair_sat_l(e,H,v)⟫

variable {w U T C P D b : M.Domain}

theoremₛ table_value_total (prod : M.IsCartesianProduct pairs D P w)
    (fn : M.IsSetFunctionFromTo pairs C D w) {p j}
    (hp : M.mem p P) (hj : M.mem j w) :
    ∃ v, M.mem v w ∧ TableValue_d M C p j v := by
  obtain_dep ⟨d,dpj⟩ := (pairs).total p j
  obtain_dep ⟨v,hv,dv⟩ := fn.2.2 d ((prod d).mpr ⟨p,hp,j,hj,dpj⟩)
  exact ⟨v,hv,d,dpj,dv⟩

theorem table_value_unique (fn : M.IsSetFunctionFromTo pairs C D w)
    {p j v v'} (a : TableValue_d M C p j v)
    (a' : TableValue_d M C p j v') : v=v' := by
  obtain ⟨d,dpj,dv⟩ := a
  obtain ⟨e,epj,ev⟩ := a'
  have same := kpair_unique_l M Z.1 dpj epj
  subst e
  exact fn.1.2 d v v' dv ev

theoremₛ equinumerous_finite_transfer (hw : M.IsOmega w)
    {X Y} (fin : Finite_d pairs w X) (eq : M.Equinumerous pairs X Y) :
    Finite_d pairs w Y := by
  obtain_dep ⟨n,hn,f,hf⟩ := fin
  obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
  obtain_dep ⟨h,hh⟩ := ZF.exists_compositionInjection zf pairs hg.1 hf
  exact ⟨n,hn,h,hh⟩

/-- Actual data for a single section, not a choice of a bound on its
external set of names. -/
theoremₛ selective_one_slice (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (ram : RawHomFinite_d pairs w U) (tf : Finite_d pairs w T)
    (pow : M.IsPowerSetOf P w) (prod : M.IsCartesianProduct pairs D P w)
    (fn : M.IsSetFunctionFromTo pairs C D w)
    (bf : M.IsSetFunctionFromTo pairs b w w)
    (bounded : ∀ p j v k, TableValue_d M C p j v → Entry_d M j k b → M.mem v k)
    {A j} (aw : M.MemberSubset A w) (hj : M.mem j w) :
    ∃ H, M.mem H U ∧ ∃ v, M.mem v w ∧ SliceGood_d pairs w T C A j H v := by
  by_cases possible : ∃ Q, M.MemberSubset Q w ∧ M.Equinumerous pairs T Q ∧ M.MemberSubset A Q
  · obtain_dep ⟨Q,qw,qt,aq⟩ := possible
    obtainₛ B,blaw := ⟪x ∈ Q | x ∉ A⟫
    have qf := equinumerous_finite_transfer Z hw tf qt
    have bfin := ZF.finite_subset_l pairs zf qf (fun x hx => ((blaw x).mp hx).1)
    have afin := ZF.finite_subset_l pairs zf qf aq
    obtain_dep ⟨k,hk,jk⟩ := bf.2.2 j hj
    have kfin : Finite_d pairs w k := ⟨k,hk,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨Gprod,gprod⟩ := ZF.exists_cartesianProduct zf pairs P w
    obtainₛ G,gLaw := ⟪d ∈ Gprod | ∃ p v R, kpair_sat_l(d,p,v) ∧
      (∀ y, y ∈ R ↔ y ∈ A ∨ y ∈ p) ∧ TableValue_d(C,R,j,v)⟫
    have edge p v (pw : M.MemberSubset p w) (vw : M.mem v w) :
        Entry_d M p v G ↔ ∃ R, (∀ y, M.mem y R ↔ M.mem y A ∨ M.mem y p) ∧
          TableValue_d M C R j v := by
      constructor
      · rintro ⟨d,dpv,dg⟩
        obtain_dep ⟨p',v',R,dpv',rLaw,hit⟩ := ((gLaw d).mp dg).2
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M dpv dpv'
        exact ⟨R,rLaw,hit⟩
      · rintro ⟨R,rLaw,hit⟩
        obtain_dep ⟨d,dpv⟩ := (pairs).total p v
        exact ⟨d,dpv,(gLaw d).mpr ⟨(gprod d).mpr ⟨p,(pow p).mpr pw,v,vw,dpv⟩,
          p,v,R,dpv,rLaw,hit⟩⟩
    have tot p (pw : M.MemberSubset p w) (_ : M.Equinumerous pairs B p) :
        ∃ v, M.mem v k ∧ Entry_d M p v G := by
      obtainₛ R,rLaw := ⟪A ∪ p⟫
      have rw : M.MemberSubset R w := fun y hy => ((rLaw y).mp hy).elim (aw y) (pw y)
      obtain_dep ⟨v,hv,hit⟩ := table_value_total Z prod fn ((pow R).mpr rw) hj
      exact ⟨v,bounded R j v k hit jk,(edge p v pw hv).mpr ⟨R,rLaw,hit⟩⟩
    obtain_dep ⟨H,hH,_,v,hv,hom⟩ := (selective_finite_alphabet Z hw uf ram bfin k kfin)
      (fun y hy => (hw.isOrdinal kp).transitive k hk y hy) w uf.1.2.1 G tot
    refine ⟨H,hH,v,hv,?_⟩
    intro R rw rt ar residual
    obtainₛ p,pLaw := ⟪x ∈ R | x ∉ A⟫
    have eq := (qt.symm zf pairs).trans zf pairs rt
    have size := common_erase_finite Z hw A afin Q R B p qf eq aq ar blaw pLaw
    have ph : M.MemberSubset p H := fun y hy => residual y ((pLaw y).mp hy).1 ((pLaw y).mp hy).2
    obtain_dep ⟨R',rLaw,hit⟩ := (edge p v (fun y hy => rw y ((pLaw y).mp hy).1) hv).mp
      (hom p ph size)
    have e := Z.1.eq_of_same_members R' R (fun y => (rLaw y).trans ⟨
      fun h => h.elim (ar y) (fun hy => ((pLaw y).mp hy).1),
      fun hy => (Classical.em (M.mem y A)).elim Or.inl (fun hn => Or.inr ((pLaw y).mpr ⟨hy,hn⟩))⟩)
    exact e ▸ hit
  · obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨w,uf.1.2.1,o,ho,fun p pw pt ap _ => (possible ⟨p,pw,pt,ap⟩).elim⟩

/-- Uniformize every internal prefix and coordinate into a single
actual table. No external choices of model objects enter the result. -/
theoremₛ selective_slice_table (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (ram : RawHomFinite_d pairs w U) (tf : Finite_d pairs w T)
    (pow : M.IsPowerSetOf P w) (prod : M.IsCartesianProduct pairs D P w)
    (fn : M.IsSetFunctionFromTo pairs C D w)
    (bf : M.IsSetFunctionFromTo pairs b w w)
    (bounded : ∀ p j v k, TableValue_d M C p j v → Entry_d M j k b → M.mem v k) :
    ∃ E F, M.IsCartesianProduct pairs E U w ∧ M.IsSetFunctionFromTo pairs F D E ∧
      (∀ A j, M.MemberSubset A w → M.mem j w →
        ∃ H v, M.mem H U ∧ M.mem v w ∧ SelectedSlice_d M F A j H v) ∧
      (∀ A j H v, SelectedSlice_d M F A j H v →
        M.mem H U ∧ M.mem v w ∧ SliceGood_d pairs w T C A j H v) := by
  obtain_dep ⟨E,prodE⟩ := ZF.exists_cartesianProduct zf pairs U w
  let ρ := (((Definable.nilEnv w).push w).push T).push C
  let φ : BinarySchema 3 := {
    code := closedₛ sliceChoice_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read d e : φ.denote ρ d e ↔ SliceChoice_d pairs w T C d e :=
    readₛ sliceChoice_sat_l pairs Z.1 ((ρ.push d).push e) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ff,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := E) (by
    intro d hd
    obtain_dep ⟨A,hA,j,hj,pair⟩ := (prod d).mp hd
    obtain_dep ⟨H,hH,v,hv,good⟩ := selective_one_slice Z hw uf ram tf pow prod fn bf bounded
      ((pow A).mp hA) hj
    obtain_dep ⟨e,ehv⟩ := (pairs).total H v
    exact ⟨e,(prodE e).mpr ⟨H,hH,v,hv,ehv⟩,(read d e).mpr ⟨A,j,H,v,pair,ehv,good⟩⟩)
  refine ⟨E,F,prodE,ff,?_ ,?_⟩
  · intro A j aw hj
    obtain_dep ⟨d,daj⟩ := (pairs).total A j
    obtain_dep ⟨e,he,de⟩ := ff.2.2 d ((prod d).mpr ⟨A,(pow A).mpr aw,j,hj,daj⟩)
    obtain_dep ⟨H,hH,v,hv,ehv⟩ := (prodE e).mp he
    exact ⟨H,v,hH,hv,d,e,daj,de,ehv⟩
  · intro A j H v hit
    obtain_dep ⟨d,e,daj,de,ehv⟩ := hit
    obtain_dep ⟨H',hH',v',hv',ehv'⟩ := (prodE e).mp (ff.output_mem_of_pairMember de)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ehv ehv'
    obtain_dep ⟨A',j',H'',v'',daj',ehv'',good⟩ := (read d e).mp (choose d e de)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M daj daj'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ehv ehv''
    exact ⟨hH',hv',good⟩

theorem selected_slice_unique {F E}
    (ff : M.IsSetFunctionFromTo pairs F D E)
    {A j H v H' v'} (x : SelectedSlice_d M F A j H v)
    (y : SelectedSlice_d M F A j H' v') : H=H' ∧ v=v' := by
  obtain ⟨d,e,daj,de,ehv⟩ := x
  obtain ⟨d',e',daj',de',ehv'⟩ := y
  have same := kpair_unique_l M Z.1 daj daj'
  subst d'
  have eq := ff.1.2 d e e' de de'
  subst e'
  exact kpair_injective_l M ehv ehv'

#print axioms selective_one_slice
#print axioms selective_slice_table
#print axioms selected_slice_unique
end Formalizations.MeetingMADNegativeInner
