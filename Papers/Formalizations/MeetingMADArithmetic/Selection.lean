import Formalizations.MeetingMADArithmetic.Localization
import Formalizations.MeetingMADArithmetic.SquareCone

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

theorem cubeSmall_of_finite {A : Set ℤ} (hA : A.Finite) : CubeSmall A := by
  classical
  refine ⟨hA.toFinset.card,fun d hc => ?_⟩
  have hc' : Cube d (↑hA.toFinset : Set ℤ) := by simpa using hc
  exact (cube_dim_le_card hc').le

/-- Any candidate reduction need only pull bounded affine-cube sets back
to square-small sets. For AP and finite-sums ideals this is necessary. -/
def CubeReduction (f : SquarePoint → ℕ) : Prop :=
  ∀ S : Set ℤ, CubeSmall S →
    squareIdeal.Small (fun p => (f p : ℤ) ∈ S)

def rowRaw (f : SquarePoint → ℕ) (n M : ℕ) : Set SquarePoint :=
  {p | p.val.1 = n ∧ M < f p}

theorem rowRaw_finite (f : SquarePoint → ℕ) (n M : ℕ) : (rowRaw f n M).Finite :=
  (finite_tag_prefix squareDomain_finite (n+1)).subset (fun p hp => by
    change p.val.1 = n ∧ M < f p at hp
    change p.val.1 < n+1
    omega)

noncomputable def rowFinset (f : SquarePoint → ℕ) (n M : ℕ) : Finset SquarePoint :=
  (rowRaw_finite f n M).toFinset

theorem mem_rowFinset {f : SquarePoint → ℕ} {n M : ℕ} {p : SquarePoint} :
    p ∈ rowFinset f n M ↔ p.val.1 = n ∧ M < f p := by
  simp [rowFinset,rowRaw]

def selectionRaw (E : ℕ → Finset SquarePoint) : Set SquarePoint := {p | ∃ n, p ∈ E n}

noncomputable def selectionTarget (f : SquarePoint → ℕ) (E : ℕ → Finset SquarePoint)
    (n : ℕ) : Finset ℤ := (E n).image (fun p => (f p : ℤ))

theorem above_positive {f : SquarePoint → ℕ} (hf : CubeReduction f) (M : ℕ) :
    ¬squareIdeal.Small (fun p => M < f p) := by
  have hsmall : squareIdeal.Small (fun p => (f p : ℤ) ∈ Set.Icc 0 (M : ℤ)) :=
    hf _ (cubeSmall_of_finite (Set.finite_Icc _ _))
  intro habove
  apply squareIdeal_proper
  apply squareIdeal.subset_small (squareIdeal.union_small hsmall habove)
  intro p hp
  rcases le_or_gt (f p) M with h | h
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr h

/-- Select high actual source rows above successively separated target
cutoffs. Thus no separate finite-fiber assumption on the candidate map is
needed; the selected positive raw has literal separated image packets. -/
theorem select_separated {f : SquarePoint → ℕ} (hf : CubeReduction f) :
    ∃ E : ℕ → Finset SquarePoint, ∃ idx : ℕ → ℕ,
      StrictMono idx ∧ (∀ n p, p ∈ E n → p.val.1 = idx n) ∧
      Separated (selectionTarget f E) ∧
      ¬squareIdeal.Small (fun p => p ∈ selectionRaw E) := by
  classical
  have hex (M K N : ℕ) : ∃ n ≥ N, ∃ k > K,
      HasSquare n k (trace SquareDomain {p | M < f p} n) :=
    (squarePositive_iff_not_small _).2 (above_positive hf M) K N
  choose row hrow size hsize hWitness using hex
  let next (j : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
    let i := row s.2 j (s.1+1)
    (i,2 * max s.2 ((rowFinset f i s.2).sup f)+1)
  let st : ℕ → ℕ × ℕ := Nat.rec (0,0) next
  let idx (j : ℕ) := row (st j).2 j ((st j).1+1)
  let cutoff (j : ℕ) := (st j).2
  let E (j : ℕ) := rowFinset f (idx j) (cutoff j)
  have hstate (j : ℕ) : st (j+1) = (idx j,2*max (cutoff j) ((E j).sup f)+1) := rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    have h := hrow (st (j+1)).2 (j+1) ((st (j+1)).1+1)
    change (st (j+1)).1+1 ≤ idx (j+1) at h
    rw [hstate] at h
    simpa using h)
  have hcut (j : ℕ) : cutoff (j+1) = 2*max (cutoff j) ((E j).sup f)+1 :=
    congrArg Prod.snd (hstate j)
  have hcmono : Monotone cutoff := monotone_nat_of_le_succ (fun j => by
    rw [hcut]
    have := le_max_left (cutoff j) ((E j).sup f)
    omega)
  have hmem (j : ℕ) (p : SquarePoint) (hp : p ∈ E j) :
      p.val.1 = idx j ∧ cutoff j < f p := mem_rowFinset.mp hp
  refine ⟨E,idx,hstrict,fun n p hp => (hmem n p hp).1,⟨?_,?_⟩,?_⟩
  · intro n x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Int.natCast_nonneg _
  · intro i j x y hij hx hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hp' : f p ≤ (E i).sup f := Finset.le_sup hp
    have hq' := (hmem j q hq).2
    have hbound := hcmono (Nat.succ_le_of_lt hij)
    rw [hcut] at hbound
    have hh := le_max_right (cutoff i) ((E i).sup f)
    omega
  · apply (squarePositive_iff_not_small _).1
    intro K N
    let j := max K N
    refine ⟨idx j,(le_max_right _ _).trans (hstrict.id_le j),
      size (st j).2 j ((st j).1+1),by
        have h := hsize (st j).2 j ((st j).1+1)
        dsimp [j] at *
        omega,?_⟩
    apply (hWitness (st j).2 j ((st j).1+1)).mono
    rintro t ⟨htd,ht⟩
    exact ⟨htd,j,mem_rowFinset.mpr ⟨rfl,ht⟩⟩

end Formalizations.MeetingMADArithmetic

