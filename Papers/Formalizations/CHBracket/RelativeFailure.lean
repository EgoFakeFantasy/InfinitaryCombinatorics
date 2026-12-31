import Formalizations.CHBracket.RelativeSeedTests
import Formalizations.CHBracket.RelativeTableTransfer

/-!
# A two-way test for a collision at the seeds

The left test is a relation in the source. The right test may
have parameters only in the first power. They must succeed with
the same witness. The witness space is indexed by the critical
point, as for a forcing order equipped with its enumeration.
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
variable {W : Frame (S := S) κ} (A : Power W.single) (B : Power W.double)

def Fails (R : W.X.Domain) (T : A.X.Domain) (i : S.Domain) : Prop :=
  ∃ a, S.mem a κ ∧ Rd_entry_d i a R.val ∧ Rd_entry_d i a T.val

theorem failure_table (R : W.X.Domain) (T : A.X.Domain) :
    ∃ G, S.mem G W.U ∧ ∀ i a, S.mem i κ → S.mem a κ →
      (Rd_entry_d i a G ↔ Rd_entry_d i a R.val ∧ Rd_entry_d i a T.val) := by
  obtain ⟨D,d,_,e⟩ := A.common_table T.property
  obtain ⟨G,r,h⟩ := W.cut_and R.property d
  refine ⟨_,r,fun i a m n => ?_⟩
  rw [← W.pair_entry,h,W.pair_entry,W.pair_entry,e _ _ m n]

theorem bad_set (R : W.X.Domain) (T : A.X.Domain) :
    ∃ C, S.mem C W.U ∧ ∀ i, S.mem i C ↔ S.mem i κ ∧ A.Fails R T i := by
  obtain ⟨G,r,t⟩ := A.failure_table R T
  let F : W.X.Domain := ⟨_,r⟩
  let k := W.K
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtainₛ C, c := ⟪i ∈ k | ∃ a ∈ k, Rd_entry_d(i,a,F)⟫ via sep
  refine ⟨_,C.property,fun i => ?_⟩
  constructor
  · intro h
    let x : W.X.Domain := ⟨_,W.down C.property h⟩
    obtain ⟨m,y,n,u⟩ := (c x).mp h
    exact ⟨m,y.val,n,(t _ _ m n).mp ((W.entry_iff _ _ _).mp u)⟩
  rintro ⟨m,a,n,u⟩
  let x : W.X.Domain := ⟨_,W.small m⟩
  let y : W.X.Domain := ⟨_,W.small n⟩
  exact (c x).mpr ⟨m,y,n,(W.entry_iff _ _ _).mpr ((t _ _ m n).mpr u)⟩

theorem below_iff (f : W.single.Rep) :
    S.mem (A.value f) A.firstImage ↔ W.single.Big (fun i => S.mem (W.single.val f i).val κ) :=
  (A.mem_iff f (W.single.fixed W.K)).trans (W.single.congr fun _ m => by
    rw [W.single.fixed_val _ m])

theorem collision (R : W.X.Domain) (T : A.X.Domain) :
    W.single.Big (A.Fails R T) ↔ ∃ r, S.mem r A.firstImage ∧
      Rd_entry_d κ r (A.j R).val ∧ Rd_entry_d κ r (A.sigma B T).val := by
  constructor
  · intro h
    obtain ⟨G,r,t⟩ := A.failure_table R T
    obtain ⟨f,p⟩ := W.select r
    have v : W.single.Big (fun i => S.mem (W.single.val f i).val κ ∧
        Rd_entry_d i (W.single.val f i).val R.val ∧ Rd_entry_d i (W.single.val f i).val T.val) := by
      refine W.single.mono h ?_
      rintro i m ⟨a,n,e⟩
      obtain ⟨y,z⟩ := p i m ⟨_,n,(t _ _ m n).mpr e⟩
      exact ⟨y,(t _ _ m y).mp z⟩
    obtain ⟨s,w⟩ := W.single.both.mp v
    obtain ⟨a,b⟩ := W.single.both.mp w
    have k := (A.below_iff f).mpr s
    exact ⟨_,k,(A.first_test R f).mpr a,(A.second_test B T f k).mpr b⟩
  rintro ⟨r,m,h,k⟩
  obtain ⟨f,rfl⟩ := A.covers (A.image_down m)
  have b := W.single.both.mpr ⟨(A.first_test R f).mp h,(A.second_test B T f m).mp k⟩
  exact W.single.mono (W.single.both.mpr ⟨(A.below_iff f).mp m,b⟩)
    fun _ _ a => ⟨_,a.1,a.2⟩

theorem transfer (R : W.X.Domain) (T : A.X.Domain)
    (clash : ∀ r, S.mem r A.firstImage → Rd_entry_d κ r (A.j R).val →
      Rd_entry_d κ r (A.sigma B T).val → False) :
    ∃ L, S.mem L W.D ∧ ∀ i, S.mem i L ↔ S.mem i κ ∧ ¬ A.Fails R T i := by
  obtain ⟨C,c,u⟩ := A.bad_set R T
  rcases W.decides c (fun _ t => ((u _).mp t).1) with h|⟨L,m,w⟩
  · obtain ⟨r,b,p,q⟩ := (A.collision B R T).mp ((W.single.read c u).mp h)
    exact False.elim (clash r b p q)
  exact ⟨_,m,fun i => (w i).trans (and_congr_right fun b =>
    not_congr ((u i).trans (and_iff_right b)))⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
