import Formalizations.MeetingMADNegative.FixedSourcePackage
import Formalizations.MeetingMADNegative.BooleanSummableIdeal

/-!
# The whole generated ideal, in Boolean semantics

A finite cover can use arbitrary final actor names and an actual finite
ground subset of the natural numbers. The same witness map reduces
every named generated-ideal member to the original summable source
on the membership region.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal NNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def finiteNamedUnion (F : Finset ℕ) {n : ℕ}
    (Y : Fin n → ℕ → C) (x : ℕ) : C :=
  checkReal C (F : Set ℕ) x ⊔ ⨆ i : Fin n, Y i x

noncomputable def includedValue (X Y : ℕ → C) : C :=
  ⨅ x : ℕ, (X x)ᶜ ⊔ Y x

noncomputable def generatedIdealName (member : (ℕ → C) → C) (X : ℕ → C) : C :=
  ⨆ F : Finset ℕ, ⨆ n : ℕ, ⨆ Y : Fin n → ℕ → C,
    (⨅ i : Fin n, member (Y i)) ⊓ includedValue X (finiteNamedUnion F Y)

theorem finiteNamedUnion_summable {k : ℕ → ℕ} (p : ℕ → Packet → C)
    (hp : PartitionName p) (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (F : Finset ℕ) {n : ℕ} (Y : Fin n → ℕ → C) (d : C)
    (hF : d ≤ tailRowSummable v p (checkReal C (F : Set ℕ)))
    (hY : ∀ i, d ≤ tailRowSummable v p (Y i)) :
    d ≤ tailRowSummable v p (finiteNamedUnion F Y) := by
  classical
  induction n with
  | zero =>
    have he : finiteNamedUnion F Y = checkReal C (F : Set ℕ) := by
      funext x
      simp [finiteNamedUnion]
    rwa [he]
  | succ n ih =>
    let U : ℕ → C := finiteNamedUnion F (fun i : Fin n => Y i.castSucc)
    have hU : d ≤ tailRowSummable v p U := ih _ (fun i => hY i.castSucc)
    apply tailRowSummable_union_region p hp v U (Y (Fin.last n)) _ d _ hU (hY _)
    intro x
    apply inf_le_right.trans
    unfold finiteNamedUnion
    apply sup_le
    · exact le_sup_left.trans (show U x ≤ U x ⊔ Y (Fin.last n) x from le_sup_left)
    · apply iSup_le
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact le_sup_right
      · have hj : Y j.castSucc x ≤ U x :=
          (le_iSup (fun i : Fin n => Y i.castSucc x) j).trans le_sup_right
        exact hj.trans le_sup_left

/-- A regional subset statement in Boolean values gives pointwise
inclusion on that same region. -/
theorem includedValue_point {X Y : ℕ → C} {d : C}
    (h : d ≤ includedValue X Y) (x : ℕ) : d ⊓ X x ≤ Y x := by
  calc
    _ ≤ ((X x)ᶜ ⊔ Y x) ⊓ X x := inf_le_inf (h.trans (iInf_le _ x)) le_rfl
    _ = ((X x)ᶜ ⊓ X x) ⊔ (Y x ⊓ X x) := inf_sup_right _ _ _
    _ ≤ _ := by rw [compl_inf_eq_bot,bot_sup_eq]; exact inf_le_left

/-- Each finite checked target set has summable preimage. This handles
the finite-error part of the generated ideal. -/
theorem FixedSourcePackage.finite_target_summable {E v} (P : FixedSourcePackage E v)
    (e : CompleteLatticeHom P.B C) (F : Finset ℕ) :
    tailRowSummable P.sourceWeight (fun n Q => e (genericPacket n Q))
      (checkReal C (F : Set ℕ)) = ⊤ := by
  have hF : (↑F : Set ℕ)ᶜ ∈ P.U := by
    obtain ⟨b,hb⟩ := F.finite_toSet.bddAbove
    apply P.free
    exact mem_atTop_sets.mpr ⟨b+1,fun n hn h => (Nat.not_succ_le_self b) (hn.trans (hb h))⟩
  exact old_actor_tail_forced_summable P.free e P.sourceWeight _ hF P.rows.weight_le
    (fun x => (P.rows.weight_le x.1 x.2).trans_lt (P.rows.m_finite x.1))

/-- Actual final generated-ideal membership: all actor names in any
finite cover must be admitted by the given Boolean membership name.
On that region the literal whole-source packet map has summable
preimages. The AD-family premise is its exact pairwise old-actor test. -/
theorem FixedSourcePackage.generated_ideal_reduction {E v} (P : FixedSourcePackage E v)
    (e : CompleteLatticeHom P.B C) (hLP : RelativeFiniteLaverAt e Nat.succ)
    (member : (ℕ → C) → C) (d : C) (hd : d ≤ e (cone P.full))
    (actor : ∀ X : ℕ → C, ∀ a ∈ E, d ⊓ member X ≤ equalOld X a ⊔ tailAD X a)
    (X : ℕ → C) :
    d ⊓ generatedIdealName member X ≤ sourceSummableValue P.sourceWeight
      (preimageBit (fun n Q => e (genericPacket n Q)) X) := by
  let p : ℕ → Packet → C := fun n Q => e (genericPacket n Q)
  have hp : PartitionName p := mapped_packet_partition P.free e
  rw [← tailRowSummable_eq_source p hp]
  unfold generatedIdealName
  rw [inf_iSup_eq]
  apply iSup_le
  intro F
  rw [inf_iSup_eq]
  apply iSup_le
  intro n
  rw [inf_iSup_eq]
  apply iSup_le
  intro Y
  let c := d ⊓ ((⨅ i : Fin n, member (Y i)) ⊓ includedValue X (finiteNamedUnion F Y))
  have hcd : c≤d := inf_le_left
  have hF : c ≤ tailRowSummable P.sourceWeight p (checkReal C (F : Set ℕ)) := by
    have hh := P.finite_target_summable e F
    change tailRowSummable P.sourceWeight p (checkReal C (F : Set ℕ))=⊤ at hh
    rw [hh]
    exact le_top
  have hY (i : Fin n) : c≤tailRowSummable P.sourceWeight p (Y i) := by
    have h := P.permanent_actor e hLP (Y i) c (hcd.trans hd) (fun a ha =>
      (le_inf hcd (inf_le_right.trans (inf_le_left.trans (iInf_le _ i)))).trans (actor _ a ha))
    rwa [← tailRowSummable_eq_source p hp] at h
  have hsum := finiteNamedUnion_summable p hp P.sourceWeight F Y c hF hY
  have hinc : c ≤ includedValue X (finiteNamedUnion F Y) := inf_le_right.trans inf_le_right
  apply tailRowSummable_union_region p hp P.sourceWeight (finiteNamedUnion F Y)
    (finiteNamedUnion F Y) X c _ hsum hsum
  intro x
  exact (includedValue_point hinc x).trans le_sup_left

#print axioms finiteNamedUnion_summable
#print axioms FixedSourcePackage.generated_ideal_reduction
end Formalizations.MeetingMADNegative
