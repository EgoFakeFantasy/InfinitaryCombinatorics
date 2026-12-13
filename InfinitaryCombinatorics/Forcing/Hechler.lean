import InfinitaryCombinatorics.Forcing.StemNames
import InfinitaryCombinatorics.Forcing.SmallCCC
import InfinitaryCombinatorics.Forcing.CohenLocalization

/-! The finite-family presentation of Hechler forcing and the classical
eventually different forcing. Both use old ground functions as side
conditions. The two orders differ in the digit requirement. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Stem
variable {R : ℕ → ℕ → Prop}

/-- Both orders permit any digit above the finitely many old values. -/
def AllowsLarge (R : ℕ → ℕ → Prop) := ∀ a b : ℕ, a < b → R a b

theorem AllowsLarge.free (large : AllowsLarge R) : Free R := by
  intro F
  exact ⟨F.sup id + 1,fun x hx => large x _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩

theorem AllowsLarge.unbounded (large : AllowsLarge R) (f : ℕ → ℕ) :
    leStar (generic R) (checkName _ f) = ⊥ := by
  rw [leStar_ground_right large.free.partition]
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  let g n := max (f n) ((req p).sup (fun x => x n)) + 1
  have meet (n) (x) (hx : x ∈ req p) : R (x n) (g n) :=
    large _ _ (Nat.lt_succ_of_le ((Finset.le_sup (f := fun y => y n) hx).trans (le_max_right _ _)))
  let n := max k (len p)
  obtain ⟨q,qp,hn,eq⟩ := lengthen p n g meet
  have dec : cone q ≤ generic R n (g n) :=
    (decides hn).trans_eq (congrArg (generic R n) (eq n (le_max_right _ _) hn))
  have pos : cone q ⊓ generic R n (g n) ≠ ⊥ := fun e =>
    cone_pos q (bot_unique ((le_inf le_rfl dec).trans_eq e))
  have u : cone q ≤ belowAt (generic R) n (f n) := (cone_mono qp).trans
    (l.trans ((iInf_le _ n).trans (iInf_le _ (le_max_left _ _))))
  have bad : g n ≤ f n :=
    event_of_compatible (T := (· ≤ f n)) large.free.partition pos u
  exact (Nat.lt_succ_of_le (le_max_left _ _)).not_ge bad

theorem AllowsLarge.no_ground_dom (large : AllowsLarge R) (F : Set (ℕ → ℕ)) :
    ¬ PreservesDom (Completion (Poset R)) F := fun h =>
  top_ne_bot ((h _ large.free.partition).symm.trans
    (iSup_eq_bot.mpr fun f => iSup_eq_bot.mpr fun _ => large.unbounded f))

theorem size (R : ℕ → ℕ → Prop) : #(Poset R) ≤ 𝔠 := by
  change #(Prefix × Finset (ℕ → ℕ)) ≤ 𝔠
  have pref : #Prefix ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  rw [mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  exact (mul_le_mul_left pref 𝔠).trans_eq aleph0_mul_continuum

theorem ch_values (R : ℕ → ℕ → Prop) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Completion (Poset R))) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion (Poset R))) ℵ₁ :=
  (sigmaCentered R).sigmaLinked.knaster.ccc.ch_values (size R) ch

end Stem

namespace Hechler

abbrev Poset := Stem.Poset (· ≤ ·)
theorem large : Stem.AllowsLarge (· ≤ ·) := fun _ _ h => h.le

theorem dominates (f : ℕ → ℕ) :
    PartitionName (Stem.generic (· ≤ ·)) ∧
    leStar (checkName _ f) (Stem.generic (· ≤ ·)) = ⊤ :=
  large.free.meets f

theorem bounds_ground (F : Set (ℕ → ℕ)) :
    (⨅ f ∈ F, leStar (checkName _ f) (Stem.generic (· ≤ ·))) = ⊤ :=
  top_unique (le_iInf fun f => le_iInf fun _ => (dominates f).2.ge)

end Hechler

namespace EventuallyDifferent
abbrev Poset := Stem.Poset (· ≠ ·)
theorem large : Stem.AllowsLarge (· ≠ ·) := fun _ _ h => h.ne

theorem avoids (f : ℕ → ℕ) :
    PartitionName (Stem.generic (· ≠ ·)) ∧
    tailValue different (checkName _ f) (Stem.generic (· ≠ ·)) = ⊤ :=
  large.free.meets f
end EventuallyDifferent


end InfinitaryCombinatorics.Forcing
