import Formalizations.PullbackSpectrumMAD.Foundations
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! The table-bearing distinguished generators of the actual equivariant row tower. -/
namespace PullbackSpectrumMAD

open Set Cardinal

abbrev Node := List Bool
abbrev RealCode := ℕ → Bool
abbrev Row := ℤ × Node

def preNode (x : RealCode) (n : ℕ) : Node := List.ofFn (fun i : Fin n => x i)

@[simp] theorem prefix_length (x : RealCode) (n : ℕ) : (preNode x n).length = n := by
  simp [preNode]

theorem prefix_injective (x : RealCode) : Function.Injective (preNode x) := by
  intro m n he
  simpa using congrArg List.length he

theorem prefix_eq_at {x y : RealCode} {m n k : ℕ}
    (he : preNode x m = preNode y n) (hk : k < m) : x k = y k := by
  have e : m = n := by simpa using congrArg List.length he
  subst n
  have h := List.ofFn_inj.mp he
  exact congrFun h ⟨k,hk⟩

def branch (x : RealCode) : Set Node := range (preNode x)

theorem branch_infinite (x : RealCode) : (branch x).Infinite :=
  infinite_range_of_injective (prefix_injective x)

theorem branch_ad {x y : RealCode} (hn : x ≠ y) : (branch x ∩ branch y).Finite := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by
    by_contra! h
    exact hn (funext h)
  refine ((finite_Iic k).image (preNode x)).subset ?_
  rintro z ⟨⟨m,rfl⟩,n,he⟩
  have hmk : m ≤ k := by
    by_contra! h
    exact hk (prefix_eq_at he.symm h)
  exact ⟨m,hmk,rfl⟩

theorem branch_injective : Function.Injective branch := by
  intro x y e
  by_contra h
  exact (branch_infinite x) (by simpa only [← e,inter_self] using branch_ad h)

theorem branch_family_ad : AD (range branch) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact branch_infinite x
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact branch_ad (fun e => h (congrArg branch e))

theorem branch_completion : ∃ B : Set (Set Node), range branch ⊆ B ∧ MAD B := by
  obtain ⟨B,hB,hM⟩ := adCompletion branch_family_ad
  exact ⟨B,hB,(infinite_range_of_injective branch_injective).mono hB,hM⟩

noncomputable def nodeCode : Node ↪ ℕ :=
  ⟨Classical.choose (Countable.exists_injective_nat Node),
    Classical.choose_spec (Countable.exists_injective_nat Node)⟩

def unpackRow (p : ℕ) : ℤ := Equiv.intEquivNat.symm (Nat.unpair p).1

def packRow (j : ℤ) (m : ℕ) : ℕ := Nat.pair (Equiv.intEquivNat j) m

@[simp] theorem unpack_pack (j : ℤ) (m : ℕ) : unpackRow (packRow j m) = j := by
  simp [unpackRow,packRow,Nat.unpair_pair]

theorem packRow_injective (j : ℤ) : Function.Injective (packRow j) := by
  intro m n e
  have he := congrArg Nat.unpair e
  simpa [packRow,Nat.unpair_pair] using he

variable {I L : Type} (label : L ↪ RealCode) (seed : I ↪ RealCode)
  (t : I → ℤ → L)

noncomputable def rowPoint (i : I) (k : ℤ) (p : ℕ) : Row :=
  (unpackRow p + k,
    preNode (label (t i (unpackRow p))) (nodeCode (preNode (seed i) p)))

noncomputable def rowActor (i : I) (k : ℤ) : Set Row :=
  range (rowPoint label seed t i k)

theorem rowPoint_injective (i : I) (k : ℤ) : Function.Injective (rowPoint label seed t i k) := by
  intro p q he
  have hn := congrArg (fun z : Row => z.2.length) he
  simp [rowPoint] at hn
  exact prefix_injective _ hn

theorem rowActor_infinite (i : I) (k : ℤ) : (rowActor label seed t i k).Infinite :=
  infinite_range_of_injective (rowPoint_injective label seed t i k)

theorem rowPoint_eq_length {i i' : I} {k k' : ℤ} {p p' : ℕ}
    (h : rowPoint label seed t i k p = rowPoint label seed t i' k' p') :
    preNode (seed i) p = preNode (seed i') p' := by
  apply nodeCode.injective
  simpa [rowPoint] using congrArg (fun z : Row => z.2.length) h

theorem rowActors_ad {i i' : I} {k k' : ℤ} (hn : (i,k) ≠ (i',k')) :
    (rowActor label seed t i k ∩ rowActor label seed t i' k').Finite := by
  classical
  by_cases hi : i = i'
  · subst i'
    refine finite_empty.subset ?_
    rintro _ ⟨⟨p,rfl⟩,p',he⟩
    have hep := prefix_injective _ (rowPoint_eq_length label seed t he)
    subst p'
    have hk : k' = k := by simpa [rowPoint] using congrArg Prod.fst he
    exact (hn (by rw [hk])).elim
  · have hc : seed i ≠ seed i' := fun h => hi (seed.injective h)
    obtain ⟨m,hm⟩ : ∃ m, seed i m ≠ seed i' m := by
      by_contra! h
      exact hc (funext h)
    refine ((finite_Iic m).image (rowPoint label seed t i k)).subset ?_
    rintro _ ⟨⟨p,rfl⟩,p',he⟩
    refine ⟨p,?_,rfl⟩
    change p ≤ m
    by_contra! hp
    exact hm (prefix_eq_at (rowPoint_eq_length label seed t he.symm) hp)

theorem rowActor_injective : Function.Injective (fun z : I × ℤ => rowActor label seed t z.1 z.2) := by
  intro x y e
  by_contra h
  exact (rowActor_infinite label seed t x.1 x.2)
    (by simpa only [← e,inter_self] using rowActors_ad label seed t h)

def rowShift (k : ℤ) : Row ≃ Row where
  toFun p := (p.1+k,p.2)
  invFun p := (p.1-k,p.2)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

theorem rowActor_shift (i : I) (k d : ℤ) :
    rowShift d '' rowActor label seed t i k = rowActor label seed t i (k+d) := by
  ext p
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,by simp [rowShift,rowPoint,add_assoc]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rowPoint label seed t i k j,⟨j,rfl⟩,by simp [rowShift,rowPoint,add_assoc]⟩

def rowSection (j : ℤ) (a : Set Row) : Set Node :=
  {p | (j,p) ∈ a}

theorem rowActor_section (i : I) (k j : ℤ) :
    (rowSection j (rowActor label seed t i k)).Infinite ∧
    rowSection j (rowActor label seed t i k) ⊆ branch (label (t i (j-k))) := by
  constructor
  · let h (m : ℕ) := (rowPoint label seed t i k (packRow (j-k) m)).2
    have hi : Function.Injective h := by
      intro m n he
      apply packRow_injective (j-k)
      apply prefix_injective (seed i)
      apply nodeCode.injective
      simpa [h,rowPoint] using congrArg List.length he
    refine (infinite_range_of_injective hi).mono ?_
    rintro _ ⟨m,rfl⟩
    change (j,h m) ∈ rowActor label seed t i k
    refine ⟨packRow (j-k) m,?_⟩
    simp [h,rowPoint]
  · rintro s ⟨p,hp⟩
    have hrow : unpackRow p = j-k := by
      have h := congrArg Prod.fst hp
      change unpackRow p + k = j at h
      omega
    have hnode := congrArg Prod.snd hp
    exact ⟨nodeCode (preNode (seed i) p),by simpa [rowPoint,hrow] using hnode⟩

end PullbackSpectrumMAD
