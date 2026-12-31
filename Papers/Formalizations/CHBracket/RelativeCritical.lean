import Formalizations.CHBracket.RelativeSecondSeed
import Formalizations.CHBracket.RelativeFactorGraph
import Formalizations.CHBracket.RelativeSeed

/-!
# The two critical points and the commuting square

All equalities here are equalities of elements in the ground.
In particular, the second seed and the first image are the same
set, even if the ground is externally ill-founded.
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

abbrev firstImage := (A.j W.K).val

theorem image_trans : S.TransitiveSet A.firstImage := A.j_trans (a := W.K) W.ord.transitive

theorem image_down {x} (m : S.mem x A.firstImage) : S.mem x A.U :=
  A.tr _ (A.j W.K).property _ m

theorem second_lt : S.mem B.secondSeed (B.j W.K).val := by
  apply (B.mem_iff W.right.coord (W.double.fixed W.K)).mpr
  refine W.double.all fun i p => ?_
  rw [W.double.fixed_val _ p]
  exact W.right.into _ p

theorem second_trans : S.TransitiveSet B.secondSeed := by
  intro x m y t
  obtain ⟨f,rfl⟩ := B.covers (B.tr _ (B.hit W.right.coord) _ m)
  obtain ⟨g,rfl⟩ := B.covers (B.tr _ (B.hit f) _ t)
  apply (B.mem_iff g W.right.coord).mpr
  have h := W.double.both.mpr ⟨(B.mem_iff _ _).mp m,(B.mem_iff _ _).mp t⟩
  exact W.double.mono h fun i n p =>
    (W.ord.mem (W.right.into i n)).transitive _ p.1 _ p.2

theorem k_fixes {x} (m : S.mem x A.firstImage) : (A.k B ⟨x,A.image_down m⟩).val = x := by
  obtain ⟨_,c⟩ := W.left.coded A B
  apply c.fixed W.zf A.image_trans (fun _ t => A.image_down t) _ x m
  intro y u z
  let d : A.X.Domain := ⟨_,A.image_down u⟩
  constructor
  · intro t
    have e : S.mem z B.secondSeed := by
      have l : S.mem (A.k B d).val B.secondSeed := A.below_second B d u
      exact B.second_trans _ l _ t
    obtain ⟨a,h,rfl⟩ := A.preceding B e
    exact ⟨a.val,h,(A.k_mem B a d).mp t,rfl⟩
  rintro ⟨a,b,h,rfl⟩
  exact (A.k_mem B ⟨_,A.image_down b⟩ d).mpr h

theorem second_eq : B.secondSeed = A.firstImage := by
  apply W.zfc.1.eq_of_same_members
  intro x
  constructor
  · intro t
    obtain ⟨a,m,rfl⟩ := A.preceding B t
    rw [A.k_fixes B m]
    exact m
  intro m
  have h := A.below_second B ⟨_,A.image_down m⟩ m
  rwa [A.k_fixes B m] at h

theorem sigma_moves : (A.sigma B ⟨κ,A.contains⟩).val = A.firstImage := by
  have h : (⟨κ,A.contains⟩ : A.X.Domain) = A.tag W.single.identity := Subtype.ext A.seed.symm
  rw [h]
  exact (A.on_identity B W.right).trans (A.second_eq B)

theorem k_moves : S.mem A.firstImage (A.k B (A.j W.K)).val := by
  have h := B.second_lt
  rw [A.second_eq B] at h
  rw [k,W.left.commutes]
  exact h

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
