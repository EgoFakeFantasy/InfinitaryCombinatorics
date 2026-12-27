import Formalizations.CHBracket.RelativeFixed

/-!
# The first seed and critical point in the ground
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

theorem image_below {a} (m : S.mem a κ) (y : S.Domain) :
    S.mem y (A.j ⟨a,W.small m⟩).val ↔
      ∃ i, ∃ b : S.mem i κ, S.mem i a ∧ (A.j ⟨i,W.small b⟩).val = y := by
  let d : W.X.Domain := ⟨_,W.small m⟩
  constructor
  · intro t
    obtain ⟨f,rfl⟩ := A.covers (A.tr _ (A.j d).property _ t)
    have h := (A.mem_iff f (W.single.fixed d)).mp t
    have u : W.single.Big (fun i => S.mem (W.single.val f i).val a) :=
      W.single.mono h fun _ k p => by rw [W.single.fixed_val _ k] at p; exact p
    have v : W.single.Big (fun i => S.mem (W.single.val f i).val i) :=
      W.single.mono (W.single.both.mpr ⟨u,W.above m⟩)
        fun i k p => (W.ord.mem k).transitive _ p.2 _ p.1
    obtain ⟨i,b,k⟩ := W.regress f v
    obtain ⟨_,_,n,q⟩ := W.single.point (W.single.both.mpr ⟨u,k⟩)
    refine ⟨i,b,q ▸ n,(A.eq_iff (W.single.fixed ⟨i,W.small b⟩) f).mpr ?_⟩
    exact W.single.mono k fun _ p e => (W.single.fixed_val _ p).trans (Subtype.ext e.symm)
  rintro ⟨i,b,h,rfl⟩
  exact (A.j_mem ⟨_,W.small b⟩ d).mpr h

theorem fixes {i} (m : S.mem i κ) : (A.j ⟨i,W.small m⟩).val = i := by
  obtain ⟨_,c⟩ := A.coded
  exact c.fixed W.zf W.ord.transitive (fun _ t => W.small t)
    (fun _ a y => A.image_below a y) _ m

theorem seed : A.value W.single.identity = κ := by
  apply W.zfc.1.eq_of_same_members
  intro x
  constructor
  · intro m
    obtain ⟨f,rfl⟩ := A.covers (A.tr _ (A.hit _) _ m)
    have u := (A.mem_iff _ _).mp m
    have r : W.single.Big (fun i => S.mem (W.single.val f i).val i) := by
      refine W.single.mono u fun i v h => ?_
      change S.mem (W.single.val f i).val (W.single.val W.single.identity i).val at h
      rwa [W.single.id_val v] at h
    obtain ⟨a,d,k⟩ := W.regress f r
    have e : A.value f = (A.j ⟨_,W.small d⟩).val :=
      (A.eq_iff f (W.single.fixed _)).mpr (W.single.mono k fun _ t l =>
        (Subtype.ext l).trans (W.single.fixed_val _ t).symm)
    rw [e,A.fixes d]
    exact d
  intro m
  have t : S.mem (A.j ⟨_,W.small m⟩).val (A.value W.single.identity) := by
    apply (A.mem_iff (W.single.fixed ⟨_,W.small m⟩) _).mpr
    refine W.single.mono (W.above m) fun i k b => ?_
    rw [W.single.fixed_val _ k]
    change S.mem x (W.single.val W.single.identity i).val
    rwa [W.single.id_val k]
  rwa [A.fixes m] at t

theorem moves : S.mem κ (A.j W.K).val := by
  have h : S.mem (A.value W.single.identity) (A.j W.K).val := by
    apply (A.mem_iff _ (W.single.fixed W.K)).mpr
    refine W.single.all fun i v => ?_
    rw [W.single.fixed_val _ v]
    change S.mem (W.single.val W.single.identity i).val κ
    rwa [W.single.id_val v]
  rwa [A.seed] at h

theorem contains : S.mem κ A.U := A.tr _ (A.j W.K).property _ A.moves

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
