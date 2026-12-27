import Formalizations.CHBracket.ProgramSamples

/-!
# Measure decisions for the truth of internal programs

A test obtained from the internal row induction can be separated on
the index set of the ultrapower. Consequently the local truth value
is constant on a measure-one set.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r t x y z : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Truth_d / sampleTruth_m (w U R E F n A r i) in S using I :=
  ⟪∀ f ∈ E, Sample_d(w,A,i,f) → ssat_sat_l(U,R,E,F,n,r,f)⟫

variable {W : Frame (S := S) κ} (P : Index W)
local notation "I" => pairing W.zfc

theorem truth_at (space : S.IsFunctionSpace I E w W.U) (a : Fn0_d w P.functions A)
    (hf : S.mem g E) (m : Sample_d (S := S) w A i g) :
    Truth_d I w W.U R E F n A r i ↔ Ssat_d I W.U R E F n r g := by
  refine ⟨fun h => h _ hf m,fun u f h b => ?_⟩
  obtain rfl := same_sample P a ((space _).mp hf) ((space _).mp h) m b
  exact u

structure Source (P : Index W) (w R E F n : S.Domain) : Prop where
  code : Sfm_d I w n F
  mem : ∃ d, Smem_d I d W.U R
  space : S.IsFunctionSpace I E w W.U

namespace Source
variable {P} (s : Source P w R E F n)
local notation "atRow" => Truth_d I w W.U R E F n

include s in
theorem covers (hr : S.mem r n) :
    Covers_d I W.U R E w F n (kit W).F (kit W).D r := by
  obtain ⟨_,h⟩ := s.mem
  exact Tests.all_rows (C := kit W) W.zfc W.base h s.space s.code hr

include s in
theorem read (a : Fn0_d w P.functions A) (hr : S.mem r n) :
    ∃ B, S.mem B W.U ∧ ∀ i, S.mem i B ↔ S.mem i P.I ∧ atRow A r i := by
  obtain ⟨T,h,t⟩ := table P E a
  obtain ⟨L,m,e⟩ := s.covers hr T t
  obtain ⟨B,b,d⟩ := (kit W).instances.1 _ m _ P.i_mem
  refine ⟨B,b,fun i => (d i).trans (and_congr_right fun hi => ?_)⟩
  obtain ⟨f,v,u⟩ := sample P a hi
  have k := (s.space f).mpr v
  exact (e i (W.down P.i_mem hi) f k ((h i f).mpr ⟨hi,k,u⟩)).trans
    (truth_at P s.space a k u).symm

include s in
theorem negative (a : Fn0_d w P.functions A) (hr : S.mem r n) :
    P.Big (fun i => ¬ atRow A r i) ↔ ¬ P.Big (atRow A r) := by
  obtain ⟨B,b,d⟩ := s.read a hr
  exact P.complement b d

include s in
theorem nor (a : Fn0_d w P.functions A) (hr : S.mem r n)
    (eval : Seval_d I W.U R E F n H) (h : Rd_entry_d r c F)
    (o : Sop_d I 2 c i j) (hi : S.mem i r) (hj : S.mem j r) :
    P.Big (atRow A r) ↔ ¬ (P.Big (atRow A i) ∨ P.Big (atRow A j)) := by
  have tr := s.code.2.1.1.transitive _ hr
  rw [not_or,← s.negative a (tr _ hi),← s.negative a (tr _ hj),← P.both]
  apply P.congr
  intro x m
  obtain ⟨f,k,t⟩ := sample P a m
  have u := (s.space _).mpr k
  rw [truth_at P s.space a u t,truth_at P s.space a u t,truth_at P s.space a u t,
    ssat_nor_l I W.zf s.code eval h o u,not_or]

end Source

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
