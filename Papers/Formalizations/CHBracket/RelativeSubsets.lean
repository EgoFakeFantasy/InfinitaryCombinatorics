import Formalizations.CHBracket.RelativeDiagram

/-!
# The first ultrapower has exactly the old subsets of the critical point

To descend a new subset, test each fixed ordinal against the values
of a representative. Reading the large rows of the transposed table
uses precisely weak amenability.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem old_subset {X} (m : S.mem X W.U) (s : S.MemberSubset X κ) :
    S.mem X A.U := by
  let v : W.X.Domain := ⟨_,m⟩
  let k : A.X.Domain := ⟨_,A.contains⟩
  let Y := A.j v
  have K := ZFCMinus.models_kp_l A.theory
  obtainₛ B, h := ⟪x ∈ k | x ∈ Y⟫ via₀ K
  have read (i) (b : S.mem i κ) : S.mem i Y.val ↔ S.mem i X := by
    have q := A.j_mem ⟨_,W.small b⟩ v
    rw [A.fixes b] at q
    exact q
  have eq : X = B.val := by
    apply W.zfc.1.eq_of_same_members
    intro i
    constructor
    · intro a
      have b := s _ a
      exact (h ⟨_,A.tr _ A.contains _ b⟩).mpr ⟨b,(read _ b).mpr a⟩
    intro b
    obtain ⟨a,y⟩ := (h ⟨_,A.tr _ B.property _ b⟩).mp b
    exact (read _ a).mp y
  exact eq.symm ▸ B.property

theorem subset_trace (f : W.single.Rep) :
    ∃ C, S.mem C W.U ∧ ∀ i, S.mem i C ↔ S.mem i κ ∧ S.mem i (A.value f) := by
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let F := f.graph
  obtain ⟨D,d⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ R, r := ⟪p ∈ D | ∃ i j, kpair0_sat_l(p,i,j) ∧
    ∃ y, Rd_entry_d(j,y,F) ∧ i ∈ y⟫ via sep
  have t : Table W.K W.K R (fun i j => ∃ y, Rd_entry_d j y F ∧ W.X.mem i y) :=
    cut_table K d r
  obtain ⟨C,m,h⟩ := W.trace R.property
  refine ⟨_,m,fun i => (h i).trans (and_congr_right fun b => ?_)⟩
  let a : W.X.Domain := ⟨_,W.small b⟩
  have l : S.mem i (A.value f) ↔
      W.single.Big (fun j => W.X.mem (W.single.val (W.single.fixed a) j) (W.single.val f j)) := by
    have q := A.mem_iff (W.single.fixed a) f
    have e : A.value (W.single.fixed a) = i := A.fixes b
    rwa [e] at q
  refine (W.single.congr fun j n => ?_).trans l.symm
  rw [W.single.fixed_val _ n,W.rectangle t b n]
  let x : W.X.Domain := ⟨_,W.small n⟩
  constructor
  · rintro ⟨y,e,u⟩
    have z : W.single.val f j = y := W.single.read_at f e
    rw [z]
    exact u
  exact fun v => ⟨_,W.single.eval_at f x n,v⟩

theorem same_subsets {X} (s : S.MemberSubset X κ) : S.mem X W.U ↔ S.mem X A.U := by
  refine ⟨fun m => A.old_subset m s,fun m => ?_⟩
  obtain ⟨f,rfl⟩ := A.covers m
  obtain ⟨C,c,h⟩ := A.subset_trace f
  have e := W.zfc.1.eq_of_same_members C (A.value f)
    (fun i => (h i).trans ⟨And.right,fun t => ⟨s _ t,t⟩⟩)
  exact e ▸ c

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
