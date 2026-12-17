import InfinitaryCombinatorics.Forcing.Boolean.Splitting

/-! An internal family below the reaping number cannot receive an
injection from the full power set of omega. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Small_d / small_m (w P A) in M using I :=
  ⟪belowReaping_sat_l(w,A) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(P,A)⟫

theoremₛ small_of_below_reaping (Z : M.Models ZFC) {w P A : M.Domain}
    (hw : M.IsOmega w) (hp : M.IsPowerSetOf P w) (h : BelowReaping_d I w A) :
    Small_d I w P A := by
  let zf := ZFC.models_zf_l Z
  have kp := ZF.modelsKP zf
  refine ⟨h, ?_⟩
  rintro ⟨f,hf,inj⟩
  obtainₛ X, hx := ⟪x ∈ P | large_sat_l(w,x)⟫
  have sub : M.MemberSubset X P := fun x h => ((hx x).mp h).1
  obtain ⟨g,hg⟩ := ZF.exists_restriction zf I f X
  have le : M.CardinalLessOrEqual I X A :=
    ⟨g,hg.isSetFunctionFromTo hf sub,fun a b c ha hb =>
      inj a b c ((hg.2 a c).mp ha).2 ((hg.2 b c).mp hb).2⟩
  obtain ⟨s,hs,cuts⟩ := h X le (fun x h => ⟨(hp x).mp (sub x h), ((hx x).mp h).2⟩)
  have hwX : M.mem w X := (hx w).mpr ⟨(hp w).mpr (fun _ h => h),
    fun k hk => ⟨k,hk,KP.mem_irrefl_d kp k,hk⟩⟩
  have hsX : M.mem s X := by
    refine (hx s).mpr ⟨(hp s).mpr hs,?_⟩
    intro k hk
    obtain ⟨n,hn,ge,_,mem⟩ := (cuts w hwX).1 k hk
    exact ⟨n,hn,ge,mem⟩
  obtain ⟨o,_,ho⟩ := hw.1.1
  obtain ⟨n,_,_,yes,no⟩ := (cuts s hsX).2 o ho
  exact no yes

end
end InfinitaryCombinatorics.Forcing.Boolean
