import YesMetaZFC.SetTheory.CumulativeOmega
import Formalizations.CHBracket.ObjectStatement
import Formalizations.CHBracket.World

/-!
# Internal binary expansion and lexicographic comparison

Read bits directly from the graph of an injection into the power set of
ω. Even in an externally ill-founded model, distinct values have a first
place of disagreement by internal separation and foundation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Sierpinski
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Bit_d / bit_m (f x i) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(x,A,f) ∧ i ∈ A⟫

set_predicate Same_d / same_m (f x y n) in M using I :=
  ⟪∀ i ∈ n, bit_sat_l(f,x,i) ↔ bit_sat_l(f,y,i)⟫

set_predicate Up_d / up_m (w f x y) in M using I :=
  ⟪∃ n ∈ w, same_sat_l(f,x,y,n) ∧ ¬ bit_sat_l(f,x,n) ∧ bit_sat_l(f,y,n)⟫

set_predicate Cut_d / cut_m (H f n x) in M using I :=
  ⟪∀ y ∈ H, x ∈ y → ¬ same_sat_l(f,x,y,n)⟫

variable {w c P f x y : M.Domain} (zf : M.Models ZF)

theorem bit_iff {A} (hf : M.IsSetInjectionFromTo I f c P)
    (h : M.PairMember I x A f) (i) : Bit_d I f x i ↔ M.mem i A := by
  constructor
  · rintro ⟨B,u,v⟩
    exact (hf.1.1.2 x B A u h) ▸ v
  exact fun a => ⟨A,h,a⟩

include zf in
theorem gap (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (hf : M.IsSetInjectionFromTo I f c P)
    (hx : M.mem x c) (hy : M.mem y c) (ne : x ≠ y) :
    ∃ i, M.mem i w ∧ Same_d I f x y i ∧ ¬ (Bit_d I f x i ↔ Bit_d I f y i) := by
  have hExt := zf.1
  obtainₛ D, hD := ⟪i ∈ w | ¬ (bit_sat_l(f,x,i) ↔ bit_sat_l(f,y,i))⟫ using I
  have nonempty : ∃ i, M.mem i D := by
    by_contra none
    obtain ⟨A,ha,u⟩ := hf.1.2.2 x hx
    obtain ⟨B,hb,v⟩ := hf.1.2.2 y hy
    have agree (i) (hi : M.mem i w) : M.mem i A ↔ M.mem i B := by
      rw [← bit_iff I hf u i,← bit_iff I hf v i]
      exact by_contra fun e => none ⟨i,(hD i).mpr ⟨hi,e⟩⟩
    have eq : A = B := hExt.eq_of_same_members _ _ fun i =>
      ⟨fun a => (agree i ((power _).mp ha _ a)).mp a,
       fun b => (agree i ((power _).mp hb _ b)).mpr b⟩
    subst B
    exact ne (hf.2 _ _ _ u v)
  obtain ⟨i,hi,first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) nonempty
  obtain ⟨iw,neq⟩ := (hD i).mp hi
  refine ⟨i,iw,fun j ji => ?_,neq⟩
  by_contra bad
  refine first j ((hD j).mpr ⟨?_,bad⟩) ji
  exact (hw.isOrdinal (ZF.modelsKP zf)).transitive _ iw _ ji

end Sierpinski

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
