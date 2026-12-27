import Formalizations.MeetingMADNegativeInner.SlalomNative

/-! Fold actual selected-packet lifts through the common selective
slalom, keeping the original row's least anchor count. -/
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
set_predicate LiftGood_d / liftGood_m (w k A p Q) in M using I :=
  ⟪Q ⊆ w ∧ Formula.satisfies_equinumerous_iff(k,Q) ∧ p ⊆ Q ∧
    ∀ x ∈ Q, x ∈ p ∨ ∃ a ∈ A, x ∈ a⟫

variable (M : Structure.{u}) in
set_predicate LiftRead_d / liftRead_m (C L R b d v) in M :=
  ⟪∃ p j, kpair_sat_l(d,p,j) ∧
    ((p ∈ R ∧ ∃ Q, entry_sat_l(p,Q,L) ∧ TableValue_d(C,Q,j,v)) ∨
      (p ∉ R ∧ ∃ k, entry_sat_l(j,k,b) ∧ v ∈ k))⟫

variable {w A U k r S : M.Domain}

/-- The full original literal rich row can be thinned so its actual
countably indexed finite names have one exponential menu function.
The minimum richness budget is preserved exactly. -/
theoremₛ selective_rich_slalom_native (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (hMin : MinRich_d pairs w A U k r S)
    {P D C b} (pow : M.IsPowerSetOf P w) (prod : M.IsCartesianProduct pairs D S w)
    (fn : M.IsSetFunctionFromTo pairs C D w)
    (bf : M.IsSetFunctionFromTo pairs b w w)
    (bpos : ∀ j k, Entry_d M j k b → ∃ v, M.mem v k)
    (bounded : ∀ p j v k, TableValue_d M C p j v → Entry_d M j k b → M.mem v k) :
    ∃ S' J, M.MemberSubset S' S ∧ MinRich_d pairs w A U k r S' ∧
      M.IsSetFunctionFromTo pairs J w P ∧ ExponentialMenus pairs w J ∧
      ∀ Q, M.mem Q S' → ∀ j V, Entry_d M j V J →
        ∃ v, M.mem v V ∧ TableValue_d M C Q j v := by
  have rich := hMin.1
  obtain_dep ⟨hk,hr,T,tLaw,Y,yU,yw,F,fA,ff,dis,lift⟩ := rich
  have tf : Finite_d pairs w T := ⟨k,hk,ZF.exists_inclusionInjection zf pairs
    (fun x hx => ((tLaw x).mp hx).1)⟩
  obtainₛ R,rlaw := ⟪p ∈ P | p ⊆ Y ∧ Formula.satisfies_equinumerous_iff(T,p)⟫ using pairs
  let ρ := (((Definable.nilEnv w).push w).push k).push F
  let φ : BinarySchema 3 := {code := closedₛ liftGood_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read p Q : φ.denote ρ p Q ↔ LiftGood_d pairs w k F p Q :=
    readₛ liftGood_sat_l pairs Z.1 ((ρ.push p).push Q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L,lf,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := R) (Y := S) (by
    intro p hp
    obtain_dep ⟨Q,hQ,qw,qe,pq,ql⟩ := lift p ((rlaw p).mp hp).2.1 ((rlaw p).mp hp).2.2
    exact ⟨Q,hQ,(read p Q).mpr ⟨qw,qe,pq,ql⟩⟩)
  obtain_dep ⟨D',prod'⟩ := ZF.exists_cartesianProduct zf pairs P w
  let η := ((((Definable.nilEnv C).push C).push L).push R).push b
  let ψ : BinarySchema 4 := {code := closedₛ liftRead_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have law d v : ψ.denote η d v ↔ LiftRead_d M C L R b d v :=
    readₛ liftRead_sat_l M Z.1 ((η.push d).push v) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C',cf,readC⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := D') (Y := w) (by
    intro d hd
    obtain_dep ⟨p,hp,j,hj,dpj⟩ := (prod' d).mp hd
    by_cases pr : M.mem p R
    · obtain_dep ⟨Q,hQ,pQ⟩ := lf.2.2 p pr
      obtain_dep ⟨v,hv,qv⟩ := table_value_total Z prod fn hQ hj
      exact ⟨v,hv,(law d v).mpr ⟨p,j,dpj,Or.inl ⟨pr,Q,pQ,qv⟩⟩⟩
    · obtain_dep ⟨m,hm,jm⟩ := bf.2.2 j hj
      obtain_dep ⟨v,vm⟩ := bpos j m jm
      exact ⟨v,(hw.isOrdinal kp).transitive m hm v vm,
        (law d v).mpr ⟨p,j,dpj,Or.inr ⟨pr,m,jm,vm⟩⟩⟩)
  have unpack p j v (val : TableValue_d M C' p j v) :
      (M.mem p R ∧ ∃ Q, Entry_d M p Q L ∧ TableValue_d M C Q j v) ∨
        (¬ M.mem p R ∧ ∃ m, Entry_d M j m b ∧ M.mem v m) := by
    obtain_dep ⟨d,dpj,dv⟩ := val
    obtain_dep ⟨p',j',dpj',h⟩ := (law d v).mp (readC d v dv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dpj dpj'
    exact h
  have cbound p j v m (val : TableValue_d M C' p j v) (jm : Entry_d M j m b) : M.mem v m := by
    rcases unpack p j v val with ⟨_,Q,_,qv⟩ | ⟨_,m',jm',vm⟩
    · exact bounded Q j v m qv jm
    · exact (bf.1.2 j m' m jm' jm) ▸ vm
  obtain_dep ⟨H,J,hH,hHY,jf,width,hit⟩ := selective_base_slalom_native Z hw uf free select
    tf yU pow prod' cf bf cbound
  obtainₛ S',sLaw := ⟪Q ∈ S | ∃ p ∈ R, p ⊆ H ∧ entry_sat_l(p,Q,L)⟫
  have sub : M.MemberSubset S' S := fun Q hQ => ((sLaw Q).mp hQ).1
  have rich' : RichAt_d pairs w A U k r S' := by
    refine ⟨hk,hr,T,tLaw,H,hH,fun x hx => yw x (hHY x hx),F,fA,ff,
      fun x hx a ha => dis x (hHY x hx) a ha,?_⟩
    intro p ph pt
    have pr : M.mem p R := (rlaw p).mpr ⟨(pow p).mpr (fun x hx => yw x (hHY x (ph x hx))),
      (fun x hx => hHY x (ph x hx)),pt⟩
    obtain_dep ⟨Q,hQ,pQ⟩ := lf.2.2 p pr
    obtain_dep ⟨qw,qe,pq,ql⟩ := (read p Q).mp (choose p Q pQ)
    exact ⟨Q,(sLaw Q).mpr ⟨hQ,p,pr,ph,pQ⟩,qw,qe,pq,ql⟩
  have min' : MinRich_d pairs w A U k r S' :=
    ⟨rich',fun s hs smaller => hMin.2 s hs (richAt_mono Z smaller sub)⟩
  refine ⟨S',J,sub,min',jf,width,?_⟩
  intro Q hQ j V jV
  obtain_dep ⟨p,pr,ph,pQ⟩ := ((sLaw Q).mp hQ).2
  obtain_dep ⟨v,vV,pv⟩ := hit p ph ((rlaw p).mp pr).2.2 j V jV
  rcases unpack p j v pv with ⟨_,Q',pQ',qv⟩ | ⟨npr,_⟩
  · exact ⟨v,vV,(lf.1.2 p Q' Q pQ' pQ) ▸ qv⟩
  · exact (npr pr).elim

#print axioms selective_rich_slalom_native
end Formalizations.MeetingMADNegativeInner
