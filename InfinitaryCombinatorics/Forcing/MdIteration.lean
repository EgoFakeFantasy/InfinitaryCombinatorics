import InfinitaryCombinatorics.Forcing.ContinuumSuccessor
import InfinitaryCombinatorics.MAD.MdGround
import InfinitaryCombinatorics.Forcing.EDJoint

/-!
# Preserve a prescribed MAD extension through the full finite-support iteration

Apply Brendle–Cardona–Mejía, Thm. 3.16, to the entire presentation,
not successively to the coordinates. The ground family is independent
of both the iteration length and the choice of presentation. All
values below are Boolean completion statements, not sentences in an
object-language theory.
-/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational MADTheory
variable {I : Type} [LinearOrder I] {A : Set (Set ℕ)}

/-- Both the original family and the tests use the same ground indices. -/
def KeptMd (C : Presentation I (· ≠ ·)) (D : Set (Set ℕ)) : Prop :=
  (∀ w : ℕ × Finset D → ℕ → C.Algebra, PartitionName w →
    #{a : D | testValue (mdTest D) w a.val ≠ ⊥} < ℵ₁) ∧
  (∀ v : ℕ → C.Algebra, InfiniteName v → (⨅ a : D, finiteOn v a.val) = ⊥) ∧
  MADValue C.Algebra ℵ₁

/-- Choose D once, before the length or presentation. -/
theorem ground_for_all_ed (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = ℵ₁ ∧ StrongMd ℵ₁ D ∧
      ∀ (J : Type) [LinearOrder J] (C : Presentation J (· ≠ ·)), KeptMd C D := by
  obtain ⟨D,sub,mad,sz,strong⟩ := MdSeed.extend_CH ch ha hc
  refine ⟨D,sub,mad,sz,strong,fun J _ C => ?_⟩
  have link := C.frechetKnaster isRegular_aleph_one aleph0_lt_aleph_one
  exact ⟨fun _ hw => FrechetKnaster.strong_md isRegular_aleph_one
      aleph0_lt_aleph_one link strong hw,
    fun _ hv => FrechetKnaster.preserves_md isRegular_aleph_one
      aleph0_lt_aleph_one link strong hv,C.small_a mad.1.2 strong sz.le⟩

/-- No separate algebra for any of the simultaneous values. -/
def JointMd {κ : Cardinal.{0}} (C : Presentation κ.ord.ToType (· ≠ ·))
    (D : Set (Set ℕ)) : Prop :=
  KeptMd C D ∧ C.ContinuumValue ∧
  BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ ∧
  DominatingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) ℵ₁ ∧
  DominatingValue (fun x : ℕ → ℕ → C.Algebra => ∀ j, InfiniteName (x j))
    (fun _ => True) (fun x s => ⨅ j, splits (x j) s) ℵ₁ ∧
  SharedValues C.Algebra κ ∧ TailPair C.Algebra different κ κ ∧
  ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair C.Algebra (avoided h) κ κ

theorem ed_values_with_mad (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = ℵ₁ ∧ StrongMd ℵ₁ D ∧
      ∀ κ : Cardinal.{0}, κ.IsRegular → ℵ₀ < κ → κ ^ ℵ₀ = κ →
        ∃ C : Presentation κ.ord.ToType (· ≠ ·), JointMd C D := by
  obtain ⟨D,sub,mad,sz,strong,all⟩ := ground_for_all_ed ch ha hc
  refine ⟨D,sub,mad,sz,strong,fun κ reg unc pow => ?_⟩
  obtain ⟨C,joint⟩ := ed_coordinate_values reg unc pow
  exact ⟨C,all _ C,joint⟩

/-- CH alone suffices for the concrete ℵ₂-length joint separation. -/
theorem ed_aleph_two_mad (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D, MAD D ∧ #D = ℵ₁ ∧ StrongMd ℵ₁ D ∧
      ∃ C : Presentation (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType (· ≠ ·), JointMd C D := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,mad,sz,strong,all⟩ := ed_values_with_mad ch ha hc
  exact ⟨D,mad,sz,strong,all _ (isRegular_succ aleph0_lt_aleph_one.le)
    (aleph0_lt_aleph_one.trans (Order.lt_succ _)) (by rw [← ch]; exact next_continuum)⟩

end InfinitaryCombinatorics.Forcing.StemIteration
