import Formalizations.CHBracket.ChangeTree
import Formalizations.CHBracket.CommonBase
import Formalizations.CHBracket.ChangeBase
import Formalizations.CHBracket.Statement

/-!
# Invariance of the double successor under Boolean isomorphism

A prescribed isomorphism of the old completions extends to the
two named steps. This allows comparison with a tower built using
different dense sets at each stage.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {H K I Y : Type} [Preorder H] [Preorder K]

open Trees

abbrev NextOn (H Y : Type) [Preorder H] :=
  CollapseStep (Step H) OmegaOne Y

def intoNext (H Y : Type) [Preorder H] :
    CompleteLatticeHom (Completion H) (Completion (NextOn H Y)) :=
  CollapseStep.projection.embed.comp Step.projection.embed

namespace DenseLink
variable {f : H → K} (h : DenseLink f)

def double (Y : Type) : Completion (NextOn K Y) ≃o Completion (NextOn H Y) :=
  (CollapseStep.change_link (Step.change_link h)).iso

theorem double_old (Y : Type) (b : Completion K) :
    h.double Y (intoNext K Y b) = intoNext H Y (h.iso b) := by
  change (CollapseStep.change_link (I := OmegaOne) (Y := Y) (Step.change_link h)).iso
    (CollapseStep.projection.embed (Step.projection.embed b)) = _
  rw [CollapseStep.change_commutes,Step.change_commutes]
  rfl

end DenseLink

open DenseLink

def nextAlong (Y : Type) (e : Completion H ≃o Completion K) :
    Completion (NextOn H Y) ≃o Completion (NextOn K Y) :=
  ((via_link e).double Y).symm.trans ((canonical K).double Y)

theorem nextAlong_old (Y : Type) (e : Completion H ≃o Completion K) (b : Completion H) :
    nextAlong Y e (intoNext H Y b) = intoNext K Y (e b) := by
  let c := (via_link e).iso.symm b
  have eq : (via_link e).iso c = b := OrderIso.apply_symm_apply _ _
  have k : ((via_link e).double Y).symm (intoNext H Y b) =
      intoNext (Nonzero K) Y c := by
    apply ((via_link e).double Y).injective
    rw [OrderIso.apply_symm_apply,double_old,eq]
  rw [nextAlong,OrderIso.trans_apply,k,double_old,← agree e c,eq]

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
