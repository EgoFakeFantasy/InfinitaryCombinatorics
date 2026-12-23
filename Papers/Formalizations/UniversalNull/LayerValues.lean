import Formalizations.UniversalNull.RowValues

/-! Exact interpretation of the existence of an open cover at one
precision. The quantified set X is an arbitrary internal subset of
the space. -/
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

theorem rowHit_read (S : Name B) (x : ℕ → B) :
    Reads (rowHit (readRow S) x)
      (fun U => ∃ W, U.model.mem W (U.proj (clopenName B)) ∧
        U.model.mem W (U.proj S) ∧ U.model.mem (U.proj (bitSet x)) W) := by
  apply compute_packet_ex (windowName B) (fun W => readRow S W ⊓ inWindow x W)
  · intro; visible_names
  intro W
  apply (Reads.mem (windowName B W) S).conj
  exact fun U => ((windowSet B W).archive_point U x).symm

theorem row_covers_value (v : B) (X : RealFamily B) (S : Name B) :
    Under v (fun U => RowCovers_d U.model (U.proj (powerName B)) (U.proj (clopenName B))
      (U.proj X.archive) (U.proj S)) ↔
      ∀ x, v ⊓ X.val x ≤ rowHit (readRow S) x := by
  unfold RowCovers_d
  rw [under_power (by intro; visible_names)]
  apply forall_congr'
  intro x
  have e : Reads (X.val x)
      (fun U => U.model.mem (U.proj (bitSet x)) (U.proj X.archive)) :=
    fun U => (X.archive_point U x).symm
  exact (under_given e).trans (under_iff (rowHit_read S x))

def Viewer.layer (U : Viewer B) (t X j S : U.model.Domain) :=
  Layer_d U.model (U.proj (powerName B)) (U.proj (clopenName B))
    (U.proj (windowName B ⊥)) (U.proj (rationalName B)) (U.proj (halfName B)) t X j S

def Viewer.outer (U : Viewer B) (t X : U.model.Domain) :=
  Outer_d U.model (U.proj omegaPacket) (U.proj (powerName B)) (U.proj (clopenName B))
    (U.proj (windowName B ⊥)) (U.proj (rationalName B)) (U.proj (halfName B)) t X

def Viewer.allLaws (U : Viewer B) (X : U.model.Domain) :=
  AllLaws_d U.model (U.proj omegaPacket) (U.proj (powerName B)) (U.proj (clopenName B))
    (U.proj (windowName B ⊥)) (U.proj (rationalName B)) (U.proj (ltName B)) (U.proj (sumName B))
    (U.proj (ratName B 0)) (U.proj (ratName B 1)) (U.proj (halfName B)) X

theorem layer_value (v : B) (t : Name B) (X : RealFamily B) (j : ℕ) (S : Name B) :
    Under v (fun U => U.layer (U.proj t) (U.proj X.archive) (U.proj (checkNat j))
      (U.proj S)) ↔ OpenLevel X (readCuts t).bounds v j (readRow S) := by
  unfold Viewer.layer Layer_d
  rw [under_and,under_and,under_and,under_iff (Reads.mem _ _),
    join_closed_value,row_small_value,row_covers_value]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.empty,h.join,h.small,h.cover⟩⟩

theorem layer_visible (t X j S : Name B) :
    Visible (fun U => U.layer (U.proj t) (U.proj X) (U.proj j) (U.proj S)) := by
  unfold Viewer.layer Layer_d JoinClosed_d JoinCell_d RowSmall_d BudgetTest_d RowCovers_d
  visible_names

theorem layer_exists (v : B) (t : Name B) (X : RealFamily B) (j : ℕ) :
    Under v (fun U => ∃ S, U.layer (U.proj t) (U.proj X.archive) (U.proj (checkNat j)) S) ↔
      ∃ W, OpenLevel X (readCuts t).bounds v j W := by
  rw [under_ex (R := fun U S => U.layer (U.proj t) (U.proj X.archive) (U.proj (checkNat j)) S)
    (layer_visible t X.archive (checkNat j))]
  constructor
  · rintro ⟨S,h⟩
    exact ⟨_,(layer_value _ _ _ _ _).mp h⟩
  rintro ⟨W,h⟩
  refine ⟨writeRow W,(layer_value _ _ _ _ _).mpr ?_⟩
  rwa [read_write_row]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
