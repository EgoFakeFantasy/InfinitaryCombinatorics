import Formalizations.CHBracket.RelativeProjection
import Formalizations.CHBracket.RelativeDiagonal

/-!
# The map on collapsed powers induced by a projection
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

theorem Index.project_neg {W : Frame (S := S) κ} (P : Index W) {n}
    (r : Fin n → P.Rep) (φ : Formula 1 n) (b : φ.FreeClosed) :
    ¬ P.Big (fun i => Formula.satisfies (P.sample r i) φ) →
      P.Big (fun i => ¬ Formula.satisfies (P.sample r i) φ) := by
  have t (i) := source_core_sat_l φ (P.sample r i)
  exact fun h => P.mono ((P.truth_neg r _ (source_core_closed_l φ b)).mpr
    (fun m => h (P.mono m (fun _ _ => (t _).mp)))) fun _ _ k u => k ((t _).mpr u)



namespace Projection
variable {W : Frame (S := S) κ} {P Q : Index W} (L : Projection P Q)

theorem formula {n} (φ : Formula 1 n) (b : φ.FreeClosed) (r : Fin n → P.Rep) :
    Q.Big (fun i => Formula.satisfies (Q.sample (L.pull ∘ r) i) φ) ↔
      P.Big (fun i => Formula.satisfies (P.sample r i) φ) :=
  L.transfer (Q.project_neg _ φ b) fun _ m =>
    Formula.closed_env_l φ b (funext fun _ => L.pull_val _ m)

theorem eq_transfer (f g : P.Rep) :
    Q.Big (fun i => Q.val (L.pull f) i = Q.val (L.pull g) i) ↔
      P.Big (fun i => P.val f i = P.val g i) := by
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have c : φ.FreeClosed := by
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  let r : Fin 2 → P.Rep := ![f,g]
  refine Iff.trans ?_ ((L.formula φ c r).trans ?_)
  · exact Q.congr fun i _ => (Formula.satisfies_extensionalEq_iff_eq W.base.1
      (Q.sample (L.pull ∘ r) i) (.bound 0) (.bound 1)).symm
  exact P.congr fun i _ => Formula.satisfies_extensionalEq_iff_eq W.base.1
    (P.sample r i) (.bound 0) (.bound 1)

variable (A : Power P) (B : Power Q)

theorem inject (f g : P.Rep) : B.value (L.pull f) = B.value (L.pull g) ↔ A.value f = A.value g :=
  (B.eq_iff _ _).trans ((L.eq_transfer _ _).trans (A.eq_iff _ _).symm)

def map (x : A.X.Domain) : B.X.Domain := B.tag (L.pull (A.onto x).choose)

theorem on_tag (f : P.Rep) : L.map A B (A.tag f) = B.tag (L.pull f) :=
  Subtype.ext ((L.inject A B _ _).mpr (congrArg Subtype.val (A.onto (A.tag f)).choose_spec))

theorem elementary : ElementaryIn (M := A.X) (N := B.X) (L.map A B) := by
  intro n φ c ρ η h
  let r := fun j => (A.onto (ρ.bound j)).choose
  have a (j) : ρ.bound j = A.tag (r j) := (A.onto _).choose_spec.symm
  have b (j) : η.bound j = B.tag ((L.pull ∘ r) j) := by
    rw [h j,a j,L.on_tag]
    rfl
  exact (A.los φ c r ρ a).trans ((L.formula φ c r).symm.trans (B.los φ c _ η b).symm)

theorem commutes (x : W.X.Domain) : L.map A B (A.j x) = B.j x := by
  rw [Power.j,L.on_tag]
  apply Subtype.ext
  apply (B.eq_iff _ _).mpr
  refine Q.all fun i m => ?_
  exact (L.pull_val _ m).trans ((P.fixed_val _ (L.into _ m)).trans (Q.fixed_val _ m).symm)

end Projection
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
