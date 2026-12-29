import Formalizations.PullbackSpectrumMAD.InnerFamilies

namespace PullbackSpectrumMAD
open Set

noncomputable def shiftRow (j : ℤ) (x : Height) : Height :=
  (x.1, x.2 + if x.1.1 = j then 1 else 0)

theorem shiftRow_inj (j : ℤ) : Function.Injective (shiftRow j) := by
  intro x y he
  have hr : x.1 = y.1 := by
    have h := congrArg Prod.fst he
    change x.1 = y.1 at h
    exact h
  have hh := congrArg Prod.snd he
  change x.2 + (if x.1.1 = j then 1 else 0) = y.2 + (if y.1.1 = j then 1 else 0) at hh
  rw [hr] at hh
  exact Prod.ext hr (Nat.add_right_cancel hh)

noncomputable def transition (j : ℤ) : Source → Target
  | Sum.inl s => Sum.inl (j,s)
  | Sum.inr u => Sum.inr (shiftRow j u)

theorem transition_inj (j : ℤ) : Function.Injective (transition j) := by
  intro x y he
  cases x <;> cases y <;> simp [transition] at he ⊢
  · exact he
  · exact shiftRow_inj j he

theorem transition_preimage (j : ℤ) (a : Set Row) (u : Set Height) :
    transition j ⁻¹' sumSet a u = sumSet (rowSection j a) (shiftRow j ⁻¹' u) := by
  ext x
  cases x <;> simp [transition,rowSection]

theorem shiftRow_rowfinite (j : ℤ) {u : Set Height} (h : RowFinite (fun x : Height => x.1.1) u) :
    AlmostEq (shiftRow j ⁻¹' u) u := by
  have h₁ : (shiftRow j ⁻¹' (u ∩ (fun x : Height => x.1.1) ⁻¹' {j})).Finite :=
    (h j).preimage (shiftRow_inj j).injOn
  refine ⟨h₁.subset ?_,(h j).subset ?_⟩
  · intro x hx
    have hj : x.1.1 = j := by
      by_contra hn
      exact hx.2 (by simpa [shiftRow,hn] using hx.1)
    exact ⟨hx.1,hj⟩
  · intro x hx
    have hj : x.1.1 = j := by
      by_contra hn
      exact hx.2 (by simpa [shiftRow,hn] using hx.1)
    exact ⟨hx.1,hj⟩

theorem shiftRow_other {u : Set Height} {j k : ℤ}
    (h : ∀ x ∈ u, x.1.1 = k) (hn : j ≠ k) : shiftRow j ⁻¹' u = u := by
  ext x
  constructor
  · intro hx
    have hr : x.1.1 = k := h (shiftRow j x) hx
    have h' : x.1.1 ≠ j := by rw [hr]; exact Ne.symm hn
    simpa [shiftRow,h'] using hx
  · intro hx
    have hr := h _ hx
    have h' : x.1.1 ≠ j := by rw [hr]; exact Ne.symm hn
    simpa [shiftRow,h'] using hx

theorem shiftRow_at_zero (j : ℤ) (a : Set Row) :
    shiftRow j ⁻¹' heightLift 0 a = heightLift 0 (a \ Prod.fst ⁻¹' {j}) := by
  ext x
  change shiftRow j x ∈ heightLift 0 a ↔ x ∈ heightLift 0 (a \ Prod.fst ⁻¹' {j})
  rw [mem_heightLift,mem_heightLift]
  by_cases h : x.1.1 = j
  · simp [shiftRow,h]
  · simp [shiftRow,h]

theorem shiftRow_single_zero (j : ℤ) (s : Set Node) :
    shiftRow j ⁻¹' heightLift 0 (rowLift j s) = ∅ := by
  rw [shiftRow_at_zero]
  ext x
  simp [mem_heightLift, mem_rowLift]
  tauto

theorem shiftRow_at_succ (j : ℤ) (h : ℕ) (s : Set Node) :
    shiftRow j ⁻¹' heightLift (h+1) (rowLift j s) = heightLift h (rowLift j s) := by
  ext x
  change shiftRow j x ∈ heightLift (h+1) (rowLift j s) ↔ x ∈ heightLift h (rowLift j s)
  simp only [mem_heightLift,mem_rowLift]
  by_cases e : x.1.1 = j
  · simp [shiftRow,e]
  · simp [shiftRow,e]

theorem heightLift_rowfinite {a : Set Row} (h : RowFinite Prod.fst a) (n : ℕ) :
    RowFinite (fun x : Height => x.1.1) (heightLift n a) := by
  intro j
  refine ((h j).image (fun x => (x,n))).subset ?_
  intro x hx
  have hh := mem_heightLift.mp hx.1
  exact ⟨x.1,⟨hh.2,hx.2⟩,Prod.ext rfl hh.1.symm⟩

theorem heightLift_single (k : ℤ) (n : ℕ) (s : Set Node) :
    ∀ x ∈ heightLift n (rowLift k s), x.1.1 = k :=
  fun x hx => (mem_rowLift.mp (mem_heightLift.mp hx).2).1

theorem rowSection_lift_other {j k : ℤ} (s : Set Node) (h : j ≠ k) :
    rowSection j (rowLift k s) = ∅ := by
  ext x
  simp [rowSection,h]

theorem rowSection_finite {a : Set Row} (h : RowFinite Prod.fst a) (j : ℤ) :
    (rowSection j a).Finite :=
  ((h j).preimage (Function.Injective.injOn (f := fun x : Node => (j,x))
    (fun _ _ e => congrArg Prod.snd e))).subset (fun x hx => ⟨hx,rfl⟩)

theorem halfTrace_shiftRow_single {s : Set FullHeight} {j : ℤ}
    (h : ∀ x ∈ s, x.1.1=j) :
    shiftRow j ⁻¹' halfTrace s = halfTrace (heightAction.act (0,-1) '' s) := by
  ext x
  constructor
  · intro hx
    have hrow : x.1.1 = j := h _ hx
    refine ⟨natHeight (shiftRow j x),hx,?_⟩
    rcases x with ⟨⟨r,p⟩,n⟩
    change r = j at hrow
    simp [shiftRow,natHeight,heightAction,hrow]
  · rintro ⟨y,hy,he⟩
    have hr : y.1.1 = j := h _ hy
    have hxrow : x.1.1 = j := by
      have he' := congrArg (fun p : FullHeight => p.1.1) he
      change y.1.1 + 0 = x.1.1 at he'
      omega
    change natHeight (shiftRow j x) ∈ s
    have hy' : natHeight (shiftRow j x) = y := by
      rcases y with ⟨⟨r,p⟩,n⟩
      rcases x with ⟨⟨r',p'⟩,n'⟩
      change r' = j at hxrow
      simp [heightAction,natHeight] at he
      simp [shiftRow,natHeight,hxrow,he.1.1,he.1.2]
      omega
    rwa [hy']

theorem transition_default {j : ℤ} {a : Set Row} {u : Set Height}
    (hA : (rowSection j a).Finite) (hu : u.Infinite)
    (h : AlmostEq (shiftRow j ⁻¹' u) u) :
    (transition j ⁻¹' sumSet a u).Infinite ∧
      AlmostSubset (transition j ⁻¹' sumSet a u) (sumSet (∅ : Set Node) u) := by
  rw [transition_preimage]
  refine ⟨sumSet_infinite_right ((infinite_almost hu h.2).mono inter_subset_right),?_⟩
  exact sumSet_almost (by simpa [AlmostSubset] using hA) h.1

theorem transition_pure_left (j : ℤ) (a : Set Row) :
    transition j ⁻¹' sumSet a (∅ : Set Height) =
      sumSet (rowSection j a) (∅ : Set Height) := by
  rw [transition_preimage]
  simp

end PullbackSpectrumMAD
