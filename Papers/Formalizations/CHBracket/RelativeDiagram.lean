import Formalizations.CHBracket.RelativeCritical

/-!
# The diagram of Section 9 over an arbitrary model

All four function graphs live in the ambient model. For each of
the maps the elementarity assertion quantifies over all formulas
of the external language with arbitrary parameters.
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

theorem sigma_fixes {i} (m : S.mem i κ) :
    (A.sigma B ⟨i,A.tr _ A.contains _ m⟩).val = i := by
  have v : A.j ⟨_,W.small m⟩ = ⟨i,A.tr _ A.contains _ m⟩ := Subtype.ext (A.fixes m)
  have l := A.image_trans _ A.moves _ m
  have e : A.sigma B (A.j ⟨_,W.small m⟩) = A.k B (A.j ⟨_,W.small m⟩) :=
    (W.right.commutes _ _ _).trans (W.left.commutes _ _ _).symm
  rw [v] at e
  rw [e]
  exact A.k_fixes B l

theorem commute (x : W.X.Domain) : A.k B (A.j x) = A.sigma B (A.j x) :=
  (W.left.commutes _ _ _).trans (W.right.commutes _ _ _).symm

theorem distinct : (A.k B ⟨_,A.contains⟩).val ≠ (A.sigma B ⟨_,A.contains⟩).val := by
  rw [A.k_fixes B A.moves,A.sigma_moves]
  intro e
  have m := A.moves
  rw [show (A.j W.K).val = κ from e.symm] at m
  exact KP.mem_irrefl_d W.kp _ m

def Diagram : Prop :=
  A.X.Models ZFCMinus ∧ B.X.Models ZFCMinus ∧
  ElementaryIn (M := W.X) (N := A.X) A.j ∧ ElementaryIn (M := W.X) (N := B.X) B.j ∧
  ElementaryIn (M := A.X) (N := B.X) (A.k B) ∧ ElementaryIn (M := A.X) (N := B.X) (A.sigma B) ∧
  (∃ j l k s, CodedMap (S := S) (A := W.U) (B := A.U) A.j j ∧
    CodedMap (S := S) (A := W.U) (B := B.U) B.j l ∧
    CodedMap (S := S) (A := A.U) (B := B.U) (A.k B) k ∧
    CodedMap (S := S) (A := A.U) (B := B.U) (A.sigma B) s) ∧
  (∀ x, A.k B (A.j x) = B.j x ∧ A.sigma B (A.j x) = B.j x) ∧
  (∀ i (m : S.mem i κ), (A.j ⟨i,W.small m⟩).val = i ∧
    (A.sigma B ⟨i,A.tr _ A.contains _ m⟩).val = i) ∧
  A.value W.single.identity = κ ∧ S.mem κ A.firstImage ∧
  B.secondSeed = A.firstImage ∧ (A.sigma B ⟨_,A.contains⟩).val = A.firstImage ∧
  (∀ x (m : S.mem x A.firstImage), (A.k B ⟨x,A.image_down m⟩).val = x) ∧
  S.mem A.firstImage (A.k B (A.j W.K)).val ∧
  (A.k B ⟨_,A.contains⟩).val ≠ (A.sigma B ⟨_,A.contains⟩).val

theorem diagram : A.Diagram B := by
  obtain ⟨j,h⟩ := A.coded
  obtain ⟨l,u⟩ := B.coded
  obtain ⟨k,t⟩ := W.left.coded A B
  obtain ⟨s,v⟩ := W.right.coded A B
  exact ⟨A.theory,B.theory,A.elementary,B.elementary,W.left.elementary A B,W.right.elementary A B,
    ⟨j,l,k,s,h,u,t,v⟩,fun x => ⟨W.left.commutes A B x,W.right.commutes A B x⟩,
    fun _ m => ⟨A.fixes m,A.sigma_fixes B m⟩,A.seed,A.moves,A.second_eq B,A.sigma_moves B,
    fun _ m => A.k_fixes B m,A.k_moves B,A.distinct B⟩

end Power

theorem Frame.diagram (W : Frame (S := S) κ) {w} (h : S.IsOmega w)
    (c : OmegaClosed_d (S := S) W.U w) :
    ∃ A : Power W.single, ∃ B : Power W.double, A.Diagram B :=
  ⟨W.single.power h (W.single_meets h c),W.double.power h (W.double_meets h c),Power.diagram _ _⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
