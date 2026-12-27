import Formalizations.CHBracket.EndHistory

/-!
# Coding a countable predecessor set and its colours

A code is a subset of the cube of the internal natural numbers. Its
first two entries give the reflexive order on the indices. Its last
entry gives the colour from the first vertex to the terminal vertex.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Row_d / row_m (R b H f m l n) in M using I :=
  ⟪∃ x ∈ H, ∃ y ∈ H, Formula.satisfies_orderedPairMem_iff(x,m,f) ∧
    Formula.satisfies_orderedPairMem_iff(y,l,f) ∧
    (Formula.satisfies_extensionalEq_iff_eq(x,y) ∨ x ∈ y) ∧ edge_sat_l(R,x,b,n)⟫

set_predicate Entry_d / entry_m (R b H f a) in M using I :=
  ⟪∃ t m l n, kpair_sat_l(a,t,n) ∧ kpair_sat_l(t,m,l) ∧ row_sat_l(R,b,H,f,m,l,n)⟫

set_predicate Records_d / records_m (w R b H f C) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(f,H,w) ∧
    ∀ m ∈ w, ∀ l ∈ w, ∀ n ∈ w, edge_sat_l(C,m,l,n) ↔ row_sat_l(R,b,H,f,m,l,n)⟫

set_predicate Code_d / code_m (w R b C) in M using I :=
  ⟪∃ H f, history_sat_l(w,R,b,H) ∧ records_sat_l(w,R,b,H,f,C)⟫

variable {w R b c P : M.Domain} (zf : M.Models ZF)

include zf in
theorem code_exists {H S X : M.Domain} (hist : History_d I w R b H)
    (small : M.CardinalLessOrEqual I H w)
    (sq : M.IsCartesianProduct I S w w) (cube : M.IsCartesianProduct I X S w)
    (pow : M.IsPowerSetOf P X) : ∃ C, M.mem C P ∧ Code_d I w R b C := by
  obtain ⟨f,hf⟩ := small
  have hExt := zf.1
  have kp {p i x : M.Domain} (h : I.Codes p i x) : KPair_d M p i x := by
    let ρ : Env M 3 := ⟨![p,i,x],fun _ => p⟩
    exact (kpair_sat_l M hExt ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((I.realizes ρ (.bound 0) (.bound 1) (.bound 2)).mpr h)
  obtainₛ C, eq := ⟪a ∈ X | entry_sat_l(R,b,H,f,a)⟫ using I
  refine ⟨C,(pow C).mpr (fun _ h => ((eq _).mp h).1),H,f,hist,hf,fun m hm l hl n hn => ?_⟩
  constructor
  · rintro ⟨t,ht,a,ha,h⟩
    obtain ⟨t',m',l',n',u,v,p⟩ := ((eq a).mp h).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M (kp ha) u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ht v
    exact p
  intro r
  obtain ⟨t,ht⟩ := I.total m l
  obtain ⟨a,ha⟩ := I.total t n
  have h := (sq t).mpr ⟨m,hm,l,hl,ht⟩
  exact ⟨t,kp ht,a,ha,(eq a).mpr ⟨(cube _).mpr ⟨t,h,n,hn,ha⟩,t,m,l,n,kp ha,kp ht,r⟩⟩

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
