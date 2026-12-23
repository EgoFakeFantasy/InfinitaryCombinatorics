import Formalizations.UniversalNull.SetConclusion

/-! A small ground set carries a sequence at each point such that
one of each pair appears on the other's list. The relation uses only
bounded quantifiers and therefore also covers mixed labels. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {J : Type} {B : Type u} [CompleteBooleanAlgebra B]

def RowsCover (g : J → ℕ → J) :=
  ∀ i j, ∃ n, g i n = j ∨ g j n = i

theorem countable_rows (small : #J ≤ ℵ₁) : ∃ g : J → ℕ → J, RowsCover g := by
  classical
  obtain ⟨ord,wf,e⟩ := Cardinal.exists_ord_eq_type_lt J
  have chooseRow (i : J) : ∃ f : ℕ → J, f 0 = i ∧ ∀ j < i, ∃ n, f n = j := by
    have h : #(Iio i) ≤ #ℕ := by
      rw [mk_nat,← lt_aleph_one_iff]
      exact (mk_Iio_lt i e).trans_le small
    obtain ⟨p⟩ := (show Nonempty (Iio i ↪ ℕ) from h)
    let f := Function.extend p (fun x : Iio i => x.val) (fun _ => i)
    refine ⟨fun n => Nat.casesOn n i f,rfl,fun j hj => ⟨p ⟨j,hj⟩ + 1,?_⟩⟩
    exact p.injective.extend_apply _ _ ⟨j,hj⟩
  choose g k a using chooseRow
  refine ⟨g,fun i j => ?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨n,d⟩ := a j i h
    exact ⟨n,.inr d⟩
  · exact ⟨0,.inl (k _)⟩
  obtain ⟨n,d⟩ := a i j h
  exact ⟨n,.inl d⟩

variable (M : Structure.{u}) in
set_predicate LabelRows_d / labelRows_m (w I R) in M :=
  ⟪(∀ i ∈ I, ∀ j ∈ I, ∃ n ∈ w, TernaryRel_d(R,i,n,j) ∨ TernaryRel_d(R,j,n,i)) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ n ∈ w,
      TernaryRel_d(R,i,n,j) → TernaryRel_d(R,i,n,k) → Formula.satisfies_extensionalEq_iff_eq(j,k)⟫

def rowGraph (B : Type u) [CompleteBooleanAlgebra B] (g : J → ℕ → J) : Name B :=
  testGrid (fun p : J × ℕ => namePair (letter B p.1) (checkNat p.2))
    (letter B) (fun p j => g p.1 p.2 = j)

theorem Viewer.row_value (U : Viewer B) (g : J → ℕ → J) (i : J) (n : ℕ) (j : J) :
    TernaryRel_d U.model (U.proj (rowGraph B g)) (U.proj (letter B i))
      (U.proj (checkNat n)) (U.proj (letter B j)) ↔ g i n = j := by
  rw [ternary_proj]
  exact testGrid_iff ((SeparatedNames.letter B J).pair (checkNat_separated B))
    (SeparatedNames.letter B J) (fun p j => g p.1 p.2 = j) (i,n) j U

theorem every_label (J : Type) {R : (U : Viewer B) → U.model.Domain → Prop}
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (t : ∀ i : J, ∀ U : Viewer B, R U (U.proj (letter B i))) :
    ∀ U : Viewer B, ∀ x, U.model.mem x (U.proj (labelsName B J)) → R U x :=
  every_packet _ h t

theorem Viewer.label_rows (U : Viewer B) {g : J → ℕ → J} (s : RowsCover g) :
    LabelRows_d U.model (U.proj omegaPacket) (U.proj (labelsName B J))
      (U.proj (rowGraph B g)) := by
  constructor
  · revert U
    refine every_label (B := B) J ?_ ?_
    · intro; visible_names
    intro i
    refine every_label (B := B) J ?_ ?_
    · intro; visible_names
    intro j U
    obtain ⟨n,h⟩ := s i j
    exact ⟨_,packet_in U checkNat n,by rwa [U.row_value,U.row_value]⟩
  revert U
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro i
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro j
  refine every_label (B := B) J ?_ ?_
  · intro; visible_names
  intro k
  index_view n
  intro U
  rw [U.row_value,U.row_value]
  exact fun h t => congrArg (fun a => U.proj (letter B a)) (h.symm.trans t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
