import InfinitaryCombinatorics.PCF.LeafTailCeiling

/-!
# One new carrier for endpoints already chosen at actual cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

/-- These properties do not mention any prior system of generators. -/
structure FloorProfiles (k : Point δ → Cardinal.{u}) (i : Point δ)
    (J : Ideal (Point δ)) (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) : Prop where
  proper : J.IsProper
  below : J.Eventually fun l => l < i
  low : ∀ m, J.Eventually fun l =>
    endpointCofs (g m) l = (g m l).cof ∧ (g m l).cof < k l
  large : ∀ m, ∀ ρ < k i, J.Eventually fun l => ρ < (g m l).cof
  actual : ∀ m, HasTrueCofinality (frame (endpointCofs (g m)) J)
    (length (finStep (k i) (r m+1)))

structure ProfileTable (k : Point δ → Cardinal.{u}) (i : Point δ)
    (J : Ideal (Point δ)) (g : ℕ → Point δ → Ordinal.{u})
    (A : Point δ × ℕ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ)) : Prop where
  matrix : FloorMatrix (k i) A B (fun n => (i,n))
  size : ∀ y, δ < A y
  agree : ∀ m, J.Eventually fun l => endpointCofs (g m) l = A (l,m)

theorem FloorProfiles.table (w : FloorProfiles k i J r g)
    (hu : ℵ₀ < δ) (hk : δ < k i) (hi : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ A B, ProfileTable k i J g A B := by
  classical
  let A (x : Point δ × ℕ) :=
    if x.1 = i then finStep (k i) (x.2+1) else max (Order.succ δ) (endpointCofs (g x.2) x.1)
  have hr (x) : (A x).IsRegular ∧ δ < A x := by
    unfold A
    split
    · exact ⟨finStep_regular (hu.trans hk).le _,hk.trans (lt_finStep_succ _ _)⟩
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (endpointCofs (g x.2) x.1) with h|h
    · rw [max_eq_right h]
      exact endpointCofs_regular _ _
    rw [max_eq_left h]
    exact isRegular_succ hu.le
  have he : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,he]
    exact (mul_le_mul' le_rfl hu.le).trans_eq (mul_eq_self hu.le)
  have hprog : ∀ y, #(Point δ × ℕ) < A y := fun y => hp.trans_lt (hr y).2
  obtain ⟨B,hB⟩ := jech_9_5 (fun y => (hr y).1) hprog
  refine ⟨A,B,⟨hi,hw,fun y => (hr y).1,hprog,hB,fun _ => if_pos rfl⟩,fun y => (hr y).2,?_⟩
  intro m
  apply J.eventually_mono (J.eventually_and w.below
    (J.eventually_and (w.low m) (w.large m _ hk)))
  rintro l ⟨hl,hlo,hhi⟩
  have hv := hhi.trans_eq hlo.1.symm
  simp only [A,if_neg hl.ne,max_eq_right (Order.succ_le_of_lt hv)]

end InfinitaryCombinatorics.PCF
