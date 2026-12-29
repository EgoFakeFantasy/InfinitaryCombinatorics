import InfinitaryCombinatorics.Invariants.SmallPowers
import InfinitaryCombinatorics.MAD.JointOrthogonal
import InfinitaryCombinatorics.MAD.SimultaneousFSigmaSeed

/-!
# Common positivity and variable Fσ targets

The background ideals are fixed once. Each further request can have
a different ideal and a different target. A successful member lies
literally inside X and has positive intersection with every target.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

/-- A positive intersection is requested on one specified target. -/
structure FSigmaRequest where
  ideal : SetIdeal ℕ
  ad : Admissible ideal
  fs : FSigma ideal
  target : Set ℕ

namespace FSigmaRequest
variable {I : Type} {J : I → SetIdeal ℕ} {X Z : Set ℕ}
    {A B : Set (Set ℕ)} {E : Set FSigmaRequest}

theorem card_le : #FSigmaRequest ≤ 𝔠 := by
  let code (t : FSigmaRequest) : {K : SetIdeal ℕ | FSigma K} × Set ℕ :=
    (⟨t.ideal,t.fs⟩,t.target)
  have inj : Function.Injective code := by
    rintro ⟨K,_,_,Y⟩ ⟨L,_,_,Z⟩ eq
    have kl : K = L := congrArg (fun t => t.1.val) eq
    have yz : Y = Z := congrArg Prod.snd eq
    subst L Z
    rfl
  apply (mk_le_of_injective inj).trans
  simp only [mk_prod,lift_id,mk_set,mk_nat,two_power_aleph0]
  exact (mul_le_mul' FSigma.card_le le_rfl).trans_eq (mul_eq_self aleph0_le_continuum)

/-- The finite-cover obstructions to a new solution are absent. -/
def Ready (J : I → SetIdeal ℕ) (A : Set (Set ℕ)) (X : Set ℕ) (E : Set FSigmaRequest) : Prop :=
  (∀ i, Positive (generatedMod (J i) A) X) ∧
  ∀ t ∈ E, Positive (generatedMod t.ideal A) (t.target ∩ X)

def Solves (X : Set ℕ) (E : Set FSigmaRequest) (a : Set ℕ) : Prop :=
  a ⊆ X ∧ ∀ t ∈ E, Positive t.ideal (t.target ∩ a)

theorem Ready.of_subset (h : Ready J A X E) (sub : B ⊆ A) : Ready J B X E := by
  have le (K : SetIdeal ℕ) : PcfProject.Ideal.Le (generatedMod K B) (generatedMod K A) :=
    generatedMod_le_iff.mpr ⟨le_generatedMod _ _,fun _ m => generatedMod_mem _ (sub m)⟩
  exact ⟨fun i s => h.1 i (le _ _ s),fun t m s => h.2 t m (le _ _ s)⟩

/-- The old family A can have any size. Only the generators in B
are required to have finite intersections with the answer. -/
theorem Ready.thin (h : Ready J A X E) (ha : ADFamily A) (inc : B ⊆ A)
    (sb : #B < pseudoIntersectionNumber) (size : #I < pseudoIntersectionNumber)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (few : #E < pseudoIntersectionNumber) :
    ∃ Z ⊆ X, (∀ a ∈ B, (Z ∩ a).Finite) ∧ Ready J A Z E := by
  let K : I ⊕ E → SetIdeal ℕ := Sum.elim J fun t => t.val.ideal
  let Y : I ⊕ E → Set ℕ := Sum.elim (fun _ => univ) fun t => t.val.target
  have si : #(I ⊕ E) < pseudoIntersectionNumber := by
    simp only [mk_sum,lift_id]
    exact add_lt_of_lt (aleph0_lt_aleph_one.trans_le pseudo_bounds.1).le size few
  have live (i) : Positive (generatedMod (K i) A) (Y i ∩ X) := by
    cases i with
    | inl i => simpa only [K,Y,Sum.elim_inl,univ_inter] using h.1 i
    | inr t => exact h.2 t.val t.property
  obtain ⟨Z,sub,thin,pos⟩ := joint_orthogonal (J := K) (Y := Y) ha inc sb si
    (Sum.rec ad fun t => t.val.ad) (Sum.rec fs fun t => t.val.fs) live
  refine ⟨Z,sub,thin,fun i => ?_,fun t m => pos (.inr ⟨t,m⟩)⟩
  simpa only [K,Y,Sum.elim_inl,univ_inter] using pos (.inl i)

end FSigmaRequest
end InfinitaryCombinatorics.MADTheory
