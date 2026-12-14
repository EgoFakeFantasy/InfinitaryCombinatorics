import InfinitaryCombinatorics.Forcing.MadBoundingFamily
import InfinitaryCombinatorics.MAD.PlusMiller

/-!
# Testing bounding by the survival of a non-⁺-Ramsey MAD

The forward construction is Guzmán, *There is a ⁺-Ramsey MAD family*,
Proposition 36. For necessity combine his Proposition 12 with the Miller
trace test (Chodounský–Guzmán, Proposition 21). The necessity statement
does not assume CH or properness. The existence criterion below is a
consequence of these results; it is not an iterated preservation theorem.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Set Cardinal MADTheory
variable {B : Type} [CompleteBooleanAlgebra B] {A : Set (Set ℕ)} {p : B}

/-- A locally infinite name can be filled outside its condition.
The whole ground family is still tested on the original condition. -/
theorem Survives.no_destruction (surv : Survives B A) (hp : p ≠ ⊥) :
    ¬ MadMiller.Destroys (generatedIdeal A) p := by
  rintro ⟨v,hv,miss⟩
  let w (n : ℕ) := v n ⊔ pᶜ
  have hw : InfiniteName w := by
    intro k
    refine top_unique ((sup_compl_eq_top (x := p)).ge.trans (sup_le ?_ ?_))
    · refine (hv.trans (iInf_le _ k)).trans (iSup_mono fun i => iSup_mono fun _ => ?_)
      exact le_sup_left
    exact le_iSup_of_le k (le_iSup_of_le le_rfl le_sup_right)
  have finite (a : A) : p ≤ finiteOn w a.val := by
    have one (i : ℕ) : AgreeOn p (v i) (w i) := by
      unfold AgreeOn w
      rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq]
    have h : AgreeOn p (finiteOn v a.val) (finiteOn w a.val) :=
      AgreeOn.join fun _ => AgreeOn.meet fun i => AgreeOn.meet fun _ =>
        AgreeOn.meet fun _ => (one i).compl
    have l := miss _ (inIdeal_of_mem a.property)
    exact (inf_eq_left.mpr l).ge.trans (h.le.trans inf_le_right)
  exact hp (bot_unique ((le_iInf finite).trans_eq (surv w hw)))

/-- Whenever any non-⁺-Ramsey MAD survives, the forcing is bounding. -/
theorem Survives.bounding (surv : Survives B A) (ha : MAD A) (neg : ¬ PlusRamsey A) :
    OmegaBounding B := by
  have red : SetIdeal.Katetov (generatedIdeal A) MadMiller.trace :=
    Classical.byContradiction fun no => neg (PlusRamsey.of_miller ha
      ((MadMiller.mad_iff_trace ha).mpr no))
  apply PreservesDom.bounding (F := univ)
  intro v hv
  let c := ⨆ g ∈ (univ : Set (ℕ → ℕ)), leStar v (checkName B g)
  change c = ⊤
  by_contra nottop
  have nz : cᶜ ≠ ⊥ := by
    intro e
    exact nottop (by rw [← compl_compl c,e,compl_bot])
  exact surv.no_destruction nz (MadMiller.from_unbounded (generated_admissible ha.1) red hv
    (fun g => compl_le_compl (le_iSup_of_le g (le_iSup_of_le (mem_univ _) le_rfl))))

theorem bounding_iff_non_ramsey_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {P : Type} [Preorder P] [Nonempty P] (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    OmegaBounding (Completion P) ↔ ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ Survives (Completion P) A := by
  refine ⟨non_ramsey_ch ch proper size,?_⟩
  rintro ⟨_,ha,n,s⟩
  exact s.bounding ha n

/-- The tests share one and the same witness. -/
theorem simultaneous_iff_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {I : Type} [Nonempty I] (small : #I ≤ 𝔠)
    (Q : I → Type) [∀ i, Preorder (Q i)] [∀ i, Nonempty (Q i)]
    (proper : ∀ i, ProperOnClub (Q i)) (size : ∀ i, #(Q i) ≤ 𝔠) :
    (∀ i, OmegaBounding (Completion (Q i))) ↔
      ∃ A, MAD A ∧ ¬ PlusRamsey A ∧ ∀ i, Survives (Completion (Q i)) A := by
  refine ⟨simultaneous_ch ch small Q proper size,?_⟩
  rintro ⟨_,ha,n,s⟩ i
  exact (s i).bounding ha n

end InfinitaryCombinatorics.Forcing.MadBounding
