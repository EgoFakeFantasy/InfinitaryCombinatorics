import FineCases

/-! # First singularizing locations

A level is recorded by its carrier, carrier order, base stock, schedule
order and schedule. At a fixed level the full cut is allowed. Hence
minimality at earlier levels rules out singularization even after all
their instructions have been used. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o : M.Domain}

set_predicate Level_d / level_m (A U L B W E) in M :=
  ⟪∃ v w, Rd_entry_d(U,v,A) ∧ kpair_sat_l(v,L,w) ∧ Rd_triple_d(w,B,W,E)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Break_d / break_m (ω U B s β) in M using I :=
  ⟪∃ p b, Finite_d(ω,p) ∧ Incl_d(p,U) ∧ Loss_d(B,s,β,p,b)⟫

set_predicate Candidate_d / candidate_m (ω A β U) in M using I :=
  ⟪Incl_d(β,U) ∧ ∃ L B W E, Level_d(A,U,L,B,W,E) ∧ Break_d(ω,U,B,E,β)⟫

set_predicate Lower_d / lower_m (ω A β U) in M using I :=
  ⟪∀ V ∈ U, ¬ Candidate_d(ω,A,β,V)⟫

set_predicate Location_d / location_m (ω A β U L B W E s) in M using I :=
  ⟪Level_d(A,U,L,B,W,E) ∧ Incl_d(β,U) ∧ Lower_d(ω,A,β,U) ∧ Seg_d(W,E,s) ∧
    Break_d(ω,U,B,s,β) ∧ Prior_d(ω,U,B,W,s,β)⟫
end

variable {Z : M.Models ZF}

theoremₛ Break_d.mono (h : Break_d (pairs Z) ω U B s β) (st : M.MemberSubset s t) :
    Break_d (pairs Z) ω U B t β := by
  obtain ⟨p,b,fp,pu,bb,g⟩ := h
  exact ⟨p,b,fp,pu,bb,fun i ib bi f => g i ib bi (f.shrink st (sub_id _))⟩

theoremₛ no_break (Z : M.Models ZF) :
    ¬ Break_d (pairs Z) ω U B s β ↔
      ∀ p, Finite_d (pairs Z) ω p → M.MemberSubset p U → Abundant_d B s β p :=
  ⟨fun n p f u => abundant_iff.mpr fun ⟨b,h⟩ => n ⟨p,b,f,u,h⟩,
    fun g ⟨p,b,f,u,h⟩ => abundant_iff.mp (g p f u) ⟨b,h⟩⟩

theoremₛ Prior_d.exclude (h : Prior_d (pairs Z) ω U B W s β) (old : Earlier_d W s r) :
    ¬ Break_d (pairs Z) ω U B r β := (no_break Z).mpr (h _ old)

theoremₛ Lower_d.abundant (h : Lower_d (pairs Z) ω A β U) (vu : M.mem V U)
    (g : Level_d A V L B W E) (bv : M.MemberSubset β V) (fp : Finite_d (pairs Z) ω p)
    (pv : M.MemberSubset p V) : Abundant_d B E β p :=
  (no_break Z).mp (fun k => h V vu ⟨bv,L,B,W,E,g,k⟩) p fp pv

theoremₛ Location_d.candidate (h : Location_d (pairs Z) ω A β U L B W E s) :
    Candidate_d (pairs Z) ω A β U :=
  ⟨h.2.1,L,B,W,E,h.1,h.2.2.2.2.1.mono h.2.2.2.1.1⟩

theoremₛ cut_min (Z : M.Models ZF) (ord : Order W E)
    (bad : Break_d (pairs Z) ω U B E β) :
    ∃ s, Seg_d W E s ∧ Break_d (pairs Z) ω U B s β ∧ Prior_d (pairs Z) ω U B W s β := by
  let I := pairs Z
  obtainₛ D, read := ⟪e ∈ E | ∃ r, Pred_d(W,E,e,r) ∧ Break_d(ω,U,B,r,β)⟫ using I
  classical
  by_cases ex : ∃ e, M.mem e D
  · obtain ⟨e,ed,min⟩ := ord.least D (fun x hx => ((read x).mp hx).1) ex
    obtain ⟨ee,s,g,br⟩ := (read e).mp ed
    have seg := (g.earlier ord ee).1
    refine ⟨s,seg,br,?_⟩
    intro t old
    apply (no_break Z).mp
    intro loss
    obtain ⟨f,fs,k⟩ := old.pred Z (ord.sub seg.1)
    obtain ⟨fe,lt⟩ := (g f).mp fs
    have ft : Pred_d W E f t := by
      intro x
      rw [k x]
      exact ⟨fun a => ⟨seg.1 _ a.1,a.2⟩,fun a => ⟨seg.2 f fs x a.1 a.2,a.2⟩⟩
    rcases min f ((read f).mpr ⟨fe,t,ft,loss⟩) with eq|ef
    · subst f; exact ord.irr _ ee lt
    exact ord.asymm fe ee lt ef
  refine ⟨E,Seg_d.refl _ _,bad,?_⟩
  intro t old
  apply (no_break Z).mp
  intro loss
  obtain ⟨f,fe,k⟩ := old.pred Z ord
  exact ex ⟨f,(read f).mpr ⟨fe,t,k,loss⟩⟩

/-- Minimize over the carrier coordinates of the recorded relation. No well-foundedness
of the model's external membership relation is needed. -/
theoremₛ level_min (Z : M.Models ZF) (ex : Candidate_d (pairs Z) ω A β U) :
    ∃ V, Candidate_d (pairs Z) ω A β V ∧ Lower_d (pairs Z) ω A β V := by
  let I := pairs Z
  obtainₛ S, u := ⟪⋃A⟫
  obtainₛ T, v := ⟪⋃S⟫
  obtainₛ D, read := ⟪V ∈ T | Candidate_d(ω,A,β,V)⟫ using I
  have mem {V} (g : Candidate_d I ω A β V) : M.mem V D := by
    refine (read V).mpr ⟨?_,g⟩
    obtain ⟨_,_,_,_,_,⟨_,_,e,_⟩,_⟩ := g
    exact (rd_entry_bound_l u v e).1
  obtain ⟨V,vd,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨U,mem ex⟩
  exact ⟨V,((read V).mp vd).2,fun Y yv h => min _ (mem h) yv⟩

end InfinitaryCombinatorics.Jensen.Fine
