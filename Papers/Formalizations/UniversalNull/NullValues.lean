import Formalizations.UniversalNull.LayerValues
import Formalizations.UniversalNull.DiffuseNames

/-! Full semantic transfer of the two notions of nullity. In the
universal direction the probability is a variable of the quotient
model. The Boolean value of its validity can be strictly between
bottom and top. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

variable {X : RealFamily B} {t S : Name B} {j : ℕ}

theorem under_names :
    Under v (fun U => ∀ t, R U t) ↔ ∀ t : Name B, Under v (fun U => R U (U.proj t)) := by
  refine ⟨fun h t U e => h U e _,fun h U e t => ?_⟩
  obtain ⟨x,rfl⟩ := U.onto t
  exact h x U e

theorem layer_some_visible (t X j : Name B) :
    Visible (fun U => ∃ S, U.layer (U.proj t) (U.proj X) (U.proj j) S) :=
  Visible.ex (R := fun U S => U.layer (U.proj t) (U.proj X) (U.proj j) S)
    (layer_visible t X j)

theorem outer_visible (t X : Name B) :
    Visible (fun U => U.outer (U.proj t) (U.proj X)) := by
  apply Visible.conj
  · exact Visible.sub _ _
  apply Visible.all
  intro j
  exact (Visible.rel j _).imp (layer_some_visible t X j)

theorem allLaws_visible (X : Name B) :
    Visible (fun U => U.allLaws (U.proj X)) := by
  apply Visible.conj
  · exact Visible.sub _ _
  apply Visible.all
  intro t
  exact (probability_read t).visible.imp (outer_visible t X)

theorem outer_levels (t : Name B) (X : RealFamily B) (v : B) :
    Under v (fun U => U.outer (U.proj t) (U.proj X.archive)) ↔
    ∀ j, ∃ W, OpenLevel X (readCuts t).bounds v j W := by
  let r (U : Viewer B) (j : U.model.Domain) :=
    ∃ S, U.layer (U.proj t) (U.proj X.archive) j S
  change Under v (fun U => U.model.MemberSubset (U.proj X.archive) (U.proj (powerName B)) ∧
    ∀ j, U.model.mem j (U.proj omegaPacket) → r U j) ↔ _
  rw [under_and,and_iff_right (show Under v (fun U =>
    U.model.MemberSubset (U.proj X.archive) (U.proj (powerName B)))
    from fun U _ => X.archive_sub U),
    under_index (R := r) (layer_some_visible _ _)]
  exact forall_congr' fun j => layer_exists _ _ _ _

theorem haar_outer_value (X : RealFamily B) (v : B) :
    Under v (fun U => U.outer (U.proj (haarName B)) (U.proj X.archive)) ↔
      X.NullAt (WindowBound.constant B cantorHaar) v := by
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  rw [outer_levels,haarName,CutTable.read_write,CutTable.fixed_bounds]
  exact (RealFamily.null_iff_levels (WindowBound.constant_diffuse B cantorHaar)).symm

theorem allLaws_value (X : RealFamily B) (v : B) :
    Under v (fun U => U.allLaws (U.proj X.archive)) ↔ X.CutNull v := by
  let r (U : Viewer B) (t : U.model.Domain) :=
    U.probability t → U.outer t (U.proj X.archive)
  change Under v (fun U => U.model.MemberSubset (U.proj X.archive) (U.proj (powerName B)) ∧
    ∀ t, r U t) ↔ _
  rw [under_and,and_iff_right (show Under v (fun U =>
    U.model.MemberSubset (U.proj X.archive) (U.proj (powerName B)))
    from fun U _ => X.archive_sub U),under_names (R := r),RealFamily.cutNull_iff]
  constructor
  · intro h t p l d
    have k := (under_imp (T := fun U => U.outer (U.proj t.write) (U.proj X.archive))
      (probability_read t.write).visible).mp (h t.write) p l
    rw [probability_iff,outer_levels,CutTable.read_write] at k
    exact k d
  intro h t
  apply (under_imp (v := v) (T := fun U => U.outer (U.proj t) (U.proj X.archive))
    (probability_read t).visible).mpr
  intro p l d
  exact (outer_levels _ _ _).mpr (h (readCuts t) p l ((probability_iff _ _).mp d))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
