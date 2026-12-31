import Formalizations.CHBracket.RelativeProductLos
import Formalizations.CHBracket.RelativeCoordinates
import Formalizations.CHBracket.RelativeFixed

/-!
# Exactly which elements lie below the second coordinate?

Every first-coordinate lift of an ordinal below the first image
is below the second coordinate. Conversely the simultaneous
row choice gives a representative of any predecessor.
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

abbrev k := W.left.map A B
abbrev sigma := W.right.map A B
abbrev secondSeed := B.value W.right.coord

theorem k_tag (f : W.single.Rep) : A.k B (A.tag f) = B.tag (W.left.pull f) :=
  W.left.on_tag A B f

theorem k_mem (x y : A.X.Domain) :
    S.mem (A.k B x).val (A.k B y).val ↔ S.mem x.val y.val := by
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  let ρ : Env A.X 2 := ⟨![x,y],fun _ => x⟩
  let η : Env B.X 2 := ⟨![A.k B x,A.k B y],fun _ => A.k B x⟩
  exact (W.left.elementary A B φ ⟨rfl,rfl⟩ ρ η (fun j => by fin_cases j <;> rfl)).symm

theorem on_identity (L : Projection W.single W.double) :
    (L.map A B (A.tag W.single.identity)).val = B.value L.coord := by
  rw [L.on_tag]
  apply (B.eq_iff _ _).mpr
  refine W.double.all fun i m => ?_
  rw [L.pull_val _ m]
  exact Subtype.ext (W.single.id_val (L.into i m))

theorem lift_left (f : W.single.Rep) {i j} (m : S.mem i κ) (n : S.mem j κ) :
    W.double.val (W.left.pull f) (W.pair i j) = W.single.val f i := by
  rw [W.left.pull_val _ (W.in_box m n),W.fst_val m n]

theorem below_second (x : A.X.Domain) (h : S.mem x.val (A.j W.K).val) :
    S.mem (A.k B x).val B.secondSeed := by
  obtain ⟨f,rfl⟩ := A.onto x
  rw [A.k_tag]
  apply (B.product_mem (W.left.pull f) _).mpr
  refine W.single.mono ((A.mem_iff f (W.single.fixed W.K)).mp h) fun i m u => ?_
  rw [W.single.fixed_val _ m] at u
  refine W.single.mono (W.above (a := (W.single.val f i).val) u) fun j n e => ?_
  rw [lift_left f m n]
  change S.mem _ (W.right.atIndex (W.pair i j))
  rwa [W.snd_val m n]

theorem preceding {y} (u : S.mem y B.secondSeed) :
    ∃ x : A.X.Domain, S.mem x.val (A.j W.K).val ∧ (A.k B x).val = y := by
  obtain ⟨g,rfl⟩ := B.covers (B.tr _ (B.hit W.right.coord) _ u)
  have r := (B.product_mem _ _).mp u
  have s : W.single.Big (fun i =>
      W.single.Big (fun j => S.mem (W.double.val g (W.pair i j)).val j)) := by
    refine W.single.mono r fun i m v => W.single.mono v fun j n e => ?_
    change S.mem _ (W.right.atIndex (W.pair i j)) at e
    rwa [W.snd_val m n] at e
  obtain ⟨f,t⟩ := W.row_pressing g s
  refine ⟨A.tag f,(A.mem_iff f (W.single.fixed W.K)).mpr ?_,?_⟩
  · exact W.single.mono t fun _ m v => by rw [W.single.fixed_val _ m]; exact v.1
  rw [A.k_tag]
  apply (B.product_eq _ _).mpr
  refine W.single.mono t fun i m v => W.single.mono v.2 fun j n e => ?_
  exact (lift_left f m n).trans e.symm

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
