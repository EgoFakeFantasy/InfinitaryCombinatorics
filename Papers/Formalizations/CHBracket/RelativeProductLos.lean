import Formalizations.CHBracket.RelativeRowChoice
import Formalizations.CHBracket.RelativeDiagonal

/-!
# The double ultrapower in iterated-quantifier form

For arbitrary formulas the test on pairs belongs to the source.
The order of the two measure quantifiers below matters.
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
open YesMetaZFC.SetTheory.Internal
namespace Power
variable {W : Frame (S := S) κ} (B : Power W.double)

theorem product_los {n} (φ : Formula 1 n) (b : φ.FreeClosed)
    (r : Fin n → W.double.Rep) (ρ : Env B.X n) (t : ∀ j, ρ.bound j = B.tag (r j)) :
    Formula.satisfies ρ φ ↔
      W.single.Big (fun i => W.single.Big (fun j =>
        Formula.satisfies (W.double.sample r (W.pair i j)) φ)) := by
  obtain ⟨C,c,d⟩ := W.double.truth_set r _ (source_core_closed_l φ b)
  rw [B.los φ b r ρ t]
  exact W.fubini c (fun p => (d p).trans (and_congr_right' (source_core_sat_l φ _)))

theorem product_mem (f g : W.double.Rep) :
    S.mem (B.value f) (B.value g) ↔ W.single.Big (fun i => W.single.Big (fun j =>
      W.X.mem (W.double.val f (W.pair i j)) (W.double.val g (W.pair i j)))) := by
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  let ρ : Env B.X 2 := ⟨![B.tag f,B.tag g],fun _ => B.tag f⟩
  exact B.product_los φ ⟨rfl,rfl⟩ ![f,g] ρ (fun j => by fin_cases j <;> rfl)

theorem product_eq (f g : W.double.Rep) :
    B.value f = B.value g ↔ W.single.Big (fun i => W.single.Big (fun j =>
      W.double.val f (W.pair i j) = W.double.val g (W.pair i j))) := by
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have c : φ.FreeClosed := by
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  let ρ : Env B.X 2 := ⟨![B.tag f,B.tag g],fun _ => B.tag f⟩
  have e : B.value f = B.value g ↔ B.tag f = B.tag g :=
    ⟨fun h => Subtype.ext h,fun h => congrArg (@Subtype.val _ (fun x => S.mem x B.U)) h⟩
  exact e.trans
    ((Formula.satisfies_extensionalEq_iff_eq B.ext ρ (.bound 0) (.bound 1)).symm.trans
      ((B.product_los φ c ![f,g] ρ (fun j => by fin_cases j <;> rfl)).trans
        (W.single.congr fun i _ => W.single.congr fun j _ =>
          Formula.satisfies_extensionalEq_iff_eq W.base.1 _ _ _)))

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
