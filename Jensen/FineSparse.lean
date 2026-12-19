import FineBounded

/-! # Countably many instructions per support

The upper bound is internal. We first cover the active instructions
by the set of finite subsets of the input, then cover all the new
points by the finite outputs of those instructions. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

set_predicate Support_d / support_m (p e) in M :=
  ⟪∃ q, Rule_d(e,p,q)⟫

set_predicate Output_d / output_m (e x) in M :=
  ⟪∃ p q, Rule_d(e,p,q) ∧ x ∈ q⟫

set_predicate Active_d / active_m (s X A) in M :=
  ⟪∀ e, e ∈ A ↔ e ∈ s ∧ On_d(e,X)⟫

set_predicate Expand_d / expand_m (s X Y) in M :=
  ⟪∀ e ∈ s, ∀ p q, Rule_d(e,p,q) → Incl_d(p,X) → Incl_d(q,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sparse_d / sparse_m (ω s) in M using I :=
  ⟪∀ p A, (∀ e, e ∈ A ↔ e ∈ s ∧ Support_d(p,e)) →
    Formula.satisfies_cardinalLessOrEqual_iff(A,ω)⟫

variable {Z : M.Models ZF}

theoremₛ count_sub (Z : M.Models ZF) (small : M.CardinalLessOrEqual (pairs Z) X ω)
    (sub : M.MemberSubset Y X) : M.CardinalLessOrEqual (pairs Z) Y ω := by
  let I := pairs Z
  obtainₛ _, g := ⟪Y ↪ X⟫ using I via sub
  obtain ⟨_,f⟩ := small
  exact ZF.exists_compositionInjection Z I g f

theoremₛ Sparse_d.sub (Z : M.Models ZF) (h : Sparse_d (pairs Z) ω s)
    (ts : M.MemberSubset t s) : Sparse_d (pairs Z) ω t := by
  intro p A a
  obtainₛ D, g := ⟪e ∈ s | Support_d(p,e)⟫
  exact count_sub Z (h p D g) fun e ea =>
    (g _).mpr ⟨ts _ ((a e).mp ea).1,((a e).mp ea).2⟩

theoremₛ Sparse_d.active (H : M.Models ZFC) (hw : M.IsOmega ω)
    (h : Sparse_d (pairs Z) ω s) (data : Stock_d (pairs Z) ω U s)
    (cnt : M.CardinalLessOrEqual (pairs Z) X ω) (a : Active_d s X A) :
    M.CardinalLessOrEqual (pairs Z) A ω := by
  let I := pairs Z
  obtainₛ F, id' := ⟪idₛ(ω)⟫ using I
  obtain ⟨P,pow,pc⟩ := ZF.finite_family_space_l I Z hw
    ⟨ZF.omega_cardinal_l I Z hw,F,id'.1⟩ cnt
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  let φ : BinarySchema 0 := {code := closedₛ support_m (.bound 1) .newest}
  have read p e : φ.denote ρ p e ↔ Support_d p e := readₛ support_sat_l Z.1 ..
  apply ZFC.countable_cover_l I H hw φ ρ pc
  · intro p hp D d
    apply h p D
    intro e
    rw [d e,a e,read p e]
    refine ⟨fun l => ⟨l.1.1,l.2⟩,?_⟩
    rintro ⟨es,q,r⟩
    exact ⟨⟨es,p,q,r,((pow p).mp hp).1⟩,q,r⟩
  · intro e ea
    obtain ⟨es,p,q,r,px⟩ := (a e).mp ea
    exact ⟨p,(pow p).mpr ⟨px,(data.read es r).2.2.1⟩,(read p e).mpr ⟨q,r⟩⟩

theoremₛ Sparse_d.step (H : M.Models ZFC) (hw : M.IsOmega ω)
    (h : Sparse_d (pairs Z) ω s) (data : Stock_d (pairs Z) ω U s)
    (cnt : M.CardinalLessOrEqual (pairs Z) X ω) :
    ∃ Y, M.MemberSubset Y U ∧ M.CardinalLessOrEqual (pairs Z) Y ω ∧ Expand_d s X Y := by
  let I := pairs Z
  obtainₛ A, a := ⟪e ∈ s | On_d(e,X)⟫
  obtainₛ Y, y := ⟪x ∈ U | ∃ e ∈ A, Output_d(e,x)⟫
  refine ⟨Y,fun x xy => ((y x).mp xy).1,?_,?_⟩
  · let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
    let φ : BinarySchema 0 := {code := closedₛ output_m (.bound 1) .newest}
    have read e x : φ.denote ρ e x ↔ Output_d e x := readₛ output_sat_l Z.1 ..
    apply ZFC.countable_cover_l I H hw φ ρ (h.active H hw data cnt a)
    · intro e ea D d
      obtain ⟨es,p,q,r,_⟩ := (a e).mp ea
      apply count_sub Z (ZF.finite_countable_l I Z hw (data.read es r).2.2.2)
      intro x xd
      obtain ⟨m,n,u,xn⟩ := (read e x).mp ((d x).mp xd).2
      obtain ⟨rfl,rfl⟩ := rule_unique r u
      exact xn
    · intro x xy
      obtain ⟨_,e,ea,w⟩ := (y x).mp xy
      exact ⟨e,ea,(read e x).mpr w⟩
  · intro e es p q r px x xq
    exact (y x).mpr ⟨(data.read es r).2.1 _ xq,e,(a e).mpr ⟨es,p,q,r,px⟩,p,q,r,xq⟩

end InfinitaryCombinatorics.Jensen.Fine
