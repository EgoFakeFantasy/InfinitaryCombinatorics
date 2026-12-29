import Formalizations.PullbackSpectrumMAD.OuterData

namespace PullbackSpectrumMAD
open Set Cardinal

namespace OuterData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
    (O : OuterData label seed t) (eS : Source ≃ ℕ) (eT : Target ≃ ℕ)

noncomputable def designated (z : I × ℤ) : O.A eS eT :=
  ⟨outerLift 0 (eT '' sumSet (rowActor label seed t z.1 z.2) ∅),
    O.nonneg_mem eS eT (le_refl 0) (Or.inl ⟨_,⟨z,rfl⟩,rfl⟩)⟩

noncomputable def labActor (l : L) : O.A eS eT :=
  ⟨outerLift (-1) (eS '' sumSet (branch (label l)) ∅),
    O.neg_mem eS eT (by omega) (O.inner.S_left (O.inner.branchIn ⟨label l,rfl⟩))⟩

theorem designated_inj : Function.Injective (O.designated eS eT) := by
  intro x y h
  have he := outerLift_inj 0 (congrArg Subtype.val h)
  have he' := eT.injective.image_injective he
  exact rowActor_injective label seed t (sumSet_eq.mp he').1

theorem labActor_inj : Function.Injective (O.labActor eS eT) := by
  intro x y h
  have he := outerLift_inj (-1) (congrArg Subtype.val h)
  have he' := eS.injective.image_injective he
  exact label.injective (branch_injective (sumSet_eq.mp he').1)

theorem designated_label (z : I × ℤ) (n : ℕ) :
    (O.R eS eT).π n (O.designated eS eT z) =
      O.labActor eS eT (t z.1 ((n : ℤ)-z.2)) := by
  apply Subtype.ext
  apply O.R_eq_of_support eS eT n (O.labActor eS eT _).property
  have h := O.b_level_zero eS eT
    (InnerData.designated_support (label:=label) (seed:=seed) (t:=t) z.1 (z.2-(n:ℤ)) 0)
    (O.inner.S_left (O.inner.branchIn ⟨label (t z.1 (0-(z.2-(n:ℤ)))),rfl⟩))
  have he : outerA eT (-(n : ℤ)) '' (O.designated eS eT z).val =
      outerLift 0 (eT '' sumSet (rowActor label seed t z.1 (z.2-(n:ℤ))) ∅) := by
    unfold designated
    rw [outerA_image_lift_zero,horizontalTarget_sum,image_empty,rowActor_shift]
    rfl
  have h' := f_support_of_b eS eT n (a := (O.designated eS eT z).val)
    (b := outerLift (-1) (eS '' sumSet (branch (label (t z.1 (0-(z.2-(n:ℤ)))))) ∅))
    (he.symm ▸ h.2)
  rw [outerA_image_lift_nonzero eT n (by omega : (-1 : ℤ)≠0)] at h'
  have e : (0:ℤ)-(z.2-(n:ℤ))=(n:ℤ)-z.2 := by omega
  simpa [labActor,e] using h'.2

noncomputable def constantActor (x : RealCode) : O.A eS eT :=
  ⟨outerLift (-2) (eS '' sumSet (branch x) ∅),
    O.neg_mem eS eT (by omega) (O.inner.S_left (O.inner.branchIn ⟨x,rfl⟩))⟩

noncomputable def constantLabel (x : RealCode) : O.A eS eT :=
  ⟨outerLift (-3) (eS '' sumSet (branch x) ∅),
    O.neg_mem eS eT (by omega) (O.inner.S_left (O.inner.branchIn ⟨x,rfl⟩))⟩

theorem constantActor_inj : Function.Injective (O.constantActor eS eT) := by
  intro x y h
  exact branch_injective (sumSet_eq.mp (eS.injective.image_injective
    (outerLift_inj (-2) (congrArg Subtype.val h)))).1

theorem constantLabel_inj : Function.Injective (O.constantLabel eS eT) := by
  intro x y h
  exact branch_injective (sumSet_eq.mp (eS.injective.image_injective
    (outerLift_inj (-3) (congrArg Subtype.val h)))).1

theorem constant_labels (x : RealCode) (n : ℕ) :
    (O.R eS eT).π n (O.constantActor eS eT x) = O.constantLabel eS eT x := by
  apply Subtype.ext
  apply O.R_eq_of_support eS eT n (O.constantLabel eS eT x).property
  have h : eS '' sumSet (branch x) ∅ ∈ O.K eS eT (-2) := by
    rw [O.Kneg eS eT (by omega : (-2 : ℤ)<0)]
    exact ⟨_,O.inner.S_left (O.inner.branchIn ⟨x,rfl⟩),rfl⟩
  have hb := O.b_level_nonzero eS eT (by omega : (-2 : ℤ)≠0) h
  have he : outerA eT (-(n : ℤ)) '' (O.constantActor eS eT x).val =
      outerLift (-2) (eS '' sumSet (branch x) ∅) := outerA_image_lift_nonzero eT _ (by omega) _
  have h' := f_support_of_b eS eT n (a := (O.constantActor eS eT x).val)
    (he.symm ▸ hb.2)
  rw [outerA_image_lift_nonzero eT n (by omega : (-2 - 1 : ℤ)≠0)] at h'
  exact h'.2

/-- Exact default relation on the base transition (excluding designated
rows and the possible single-row exceptional coordinate). -/
inductive Default0 : Set Outer → Set Outer → Prop
  | level (j : ℤ) (hj : j≠0) (s : Set ℕ) (hs : s ∈ O.K eS eT j) :
      Default0 (outerLift j s) (outerLift (j-1) s)
  | glued (u : Set Height) (hu : u ∈ O.inner.E) (hn : ¬ InnerData.RowOnly 0 u) :
      Default0 (outerLift 0 (eT '' glued O.inner.C O.inner.D u))
        (outerLift (-1) (eS '' sumSet ∅ u))
  | trans (v : Set Outer) (hv : v ∈ O.U) :
      Default0 (trimOuter v) (trimOuter ((horizontalAction ℕ).act (-1) '' v))

theorem Default0.support {a b : Set Outer} (h : O.Default0 eS eT a b) :
    b ∈ O.A eS eT ∧ BSupported eS eT a b := by
  cases h with
  | level j hj s hs => exact O.b_level_nonzero eS eT hj hs
  | glued u hu hn =>
    obtain ⟨w,hw,hh,he⟩ := O.inner.glued_support hu 0
    rw [he hn] at hw hh
    exact O.b_level_zero eS eT hh hw
  | trans v hv => exact O.b_trans eS eT hv

theorem lift_eq_level {j k : ℤ} {a b : Set ℕ} (hi : a.Nonempty)
    (h : outerLift j a = outerLift k b) : j=k := by
  obtain ⟨n,hn⟩ := hi
  have hh : (j,n) ∈ outerLift j a := mem_outerLift.mpr ⟨rfl,hn⟩
  rw [h] at hh
  exact (mem_outerLift.mp hh).1

theorem finite_level_ne_trans {j : ℤ} {a : Set ℕ} (hi : a.Infinite)
    {v : Set Outer} (hv : RowFinite Prod.fst v) : outerLift j a ≠ trimOuter v := by
  intro he
  have hf : (outerLift j a).Finite := (hv j).subset (by
    intro x hx
    have h := (mem_outerLift.mp hx).1
    rw [he] at hx
    exact ⟨hx.1,h⟩)
  exact outerLift_infinite hi hf

theorem Default0.injective {a b c d : Set Outer}
    (h : O.Default0 eS eT a c) (h' : O.Default0 eS eT b d) (eq : c=d) : a=b := by
  cases h with
  | level j hj s hs =>
    have hi := (O.Kmad eS eT j).1.1 s hs
    cases h' with
    | level k hk t' ht =>
      have he : j-1=k-1 := lift_eq_level hi.nonempty eq
      have hjk : j=k := by omega
      subst k
      exact congrArg (outerLift j) (outerLift_inj (j-1) eq)
    | glued u hu hn => exfalso; exact hj (by
        have he : j-1=(-1:ℤ) := lift_eq_level hi.nonempty eq
        omega)
    | trans v hv => exact (finite_level_ne_trans hi (horizontal_invariant_finite (O.Ufin v hv) (-1)) eq).elim
  | glued u hu hn =>
    cases h' with
    | level k hk s hs => exfalso; exact hk (by
        have he : k-1=(-1:ℤ) := lift_eq_level ((O.Kmad eS eT k).1.1 s hs).nonempty eq.symm
        omega)
    | glued v hv hn' =>
      have he := eS.injective.image_injective (outerLift_inj (-1) eq)
      have huv := (sumSet_eq.mp he).2
      rw [huv]
    | trans v hv =>
      have hi : (sumSet (∅ : Set Node) u).Infinite := sumSet_infinite_right (O.inner.Emad.1.1 u hu)
      exact (finite_level_ne_trans (hi.image eS.injective.injOn) (horizontal_invariant_finite (O.Ufin v hv) (-1)) eq).elim
  | trans v hv =>
    cases h' with
    | level k hk s hs =>
      exact (finite_level_ne_trans ((O.Kmad eS eT k).1.1 s hs)
        (horizontal_invariant_finite (O.Ufin v hv) (-1)) eq.symm).elim
    | glued u hu hn =>
      have hi : (sumSet (∅ : Set Node) u).Infinite := sumSet_infinite_right (O.inner.Emad.1.1 u hu)
      exact (finite_level_ne_trans (hi.image eS.injective.injOn) (horizontal_invariant_finite (O.Ufin v hv) (-1)) eq.symm).elim
    | trans w hw =>
      have he := trimOuter_injOn O.Uad O.Ufin (O.Uinv v hv (-1)) (O.Uinv w hw (-1)) eq
      have hvw := ((horizontalAction ℕ).act (-1)).injective.image_injective he
      rw [hvw]

theorem Default0.avoidLabel {a b : Set Outer} (h : O.Default0 eS eT a b) (l : L) :
    b ≠ (O.labActor eS eT l).val := by
  cases h with
  | level j hj s hs =>
    intro he
    have hi := (O.Kmad eS eT j).1.1 s hs
    have he' : j-1=(-1:ℤ) := lift_eq_level hi.nonempty he
    exact hj (by omega)
  | glued u hu hn =>
    intro he
    have he' := eS.injective.image_injective (outerLift_inj (-1) he)
    have he'' : (∅ : Set Node) = branch (label l) := (sumSet_eq.mp he').1
    exact (branch_infinite (label l)) (by rw [← he'']; exact finite_empty)
  | trans v hv =>
    have hi : (sumSet (branch (label l)) (∅ : Set Height)).Infinite :=
      sumSet_infinite_left (branch_infinite _)
    exact fun he => finite_level_ne_trans (hi.image eS.injective.injOn)
      (horizontal_invariant_finite (O.Ufin v hv) (-1)) he.symm

def GoodAt (n : ℕ) : Set (O.A eS eT) :=
  {a | ∃ b, O.Default0 eS eT (outerA eT (-(n:ℤ)) '' a.val) b}

theorem good_label_eq (n : ℕ) {a : O.A eS eT} {b : Set Outer}
    (h : O.Default0 eS eT (outerA eT (-(n:ℤ)) '' a.val) b) :
    ((O.R eS eT).π n a).val = outerA eT n '' b := by
  obtain ⟨hb,hh⟩ := Default0.support O eS eT h
  exact O.R_eq_of_support eS eT n (O.a_image_mem eS eT n hb) (f_support_of_b eS eT n hh).2

theorem goodInj (n : ℕ) : InjOn ((O.R eS eT).π n) (O.GoodAt eS eT n) := by
  rintro a ⟨b,hb⟩ a' ⟨b',hb'⟩ he
  have he' := congrArg Subtype.val he
  rw [O.good_label_eq eS eT n hb,O.good_label_eq eS eT n hb'] at he'
  have hbb := outerA_image_injective eT n he'
  have hh := Default0.injective O eS eT hb hb' hbb
  exact Subtype.ext (outerA_image_injective eT (-(n:ℤ)) hh)

theorem goodAvoid (n : ℕ) {a : O.A eS eT} (ha : a ∈ O.GoodAt eS eT n)
    (l : L) : (O.R eS eT).π n a ≠ O.labActor eS eT l := by
  obtain ⟨b,hb⟩ := ha
  intro he
  have he' := congrArg Subtype.val he
  rw [O.good_label_eq eS eT n hb] at he'
  change outerA eT n '' b = outerLift (-1) (eS '' sumSet (branch (label l)) ∅) at he'
  have he'' := outerA_image_lift_nonzero eT n (by omega : (-1 : ℤ)≠0) (eS '' sumSet (branch (label l)) ∅)
  rw [← he''] at he'
  exact Default0.avoidLabel O eS eT hb l (outerA_image_injective eT n he')

theorem eventually_good {a : O.A eS eT} (ha : a ∉ range (O.designated eS eT)) :
    ∃ N : ℕ, ∀ n ≥ N, a ∈ O.GoodAt eS eT n := by
  obtain ⟨a,h⟩ := a
  rcases h with h|h
  · obtain ⟨j,s,hs,rfl⟩ := h
    by_cases hj : j=0
    · subst j
      rw [O.Knonneg eS eT (le_refl 0)] at hs
      obtain ⟨u,hu,rfl⟩ := hs
      rcases hu with ⟨b,hb,rfl⟩|⟨v,hv,rfl⟩
      · obtain ⟨z,rfl⟩ := hb
        exact (ha ⟨z,rfl⟩).elim
      · obtain ⟨x,hx⟩ := (O.inner.Emad.1.1 v hv).nonempty
        refine ⟨x.1.1.natAbs+1,?_⟩
        intro n hn
        have hrow : ¬ InnerData.RowOnly 0 (horizontalHeight (-(n:ℤ)) '' v) := by
          rw [InnerData.rowOnly_shift_iff]
          intro h
          have hr := h x hx
          omega
        refine ⟨outerLift (-1) (eS '' sumSet ∅ (horizontalHeight (-(n:ℤ)) '' v)),?_⟩
        change O.Default0 eS eT
          (outerA eT (-(n:ℤ)) '' outerLift 0 (eT '' glued O.inner.C O.inner.D v)) _
        rw [outerA_image_lift_zero,O.inner.glued_shift]
        exact Default0.glued _ (O.inner.Eshift _ hv) hrow
    · refine ⟨0,?_⟩
      intro n hn
      refine ⟨outerLift (j-1) s,?_⟩
      change O.Default0 eS eT (outerA eT (-(n:ℤ)) '' outerLift j s) _
      rw [outerA_image_lift_nonzero eT _ hj]
      exact Default0.level j hj s hs
  · obtain ⟨u,hu,rfl⟩ := h
    refine ⟨0,?_⟩
    intro n hn
    refine ⟨trimOuter ((horizontalAction ℕ).act (-1) '' u),?_⟩
    change O.Default0 eS eT (outerA eT (-(n:ℤ)) '' trimOuter u) _
    rw [outerA_image_trim]
    exact Default0.trans u hu

theorem Amad : MAD (O.A eS eT) := by
  refine ⟨?_,O.Amax eS eT⟩
  have hin : Infinite RealCode := Infinite.of_injective (fun n : ℕ => fun m : ℕ => decide (m=n)) (by
    intro i j h
    have he := congrFun h i
    simpa using he)
  have hi : Infinite (O.A eS eT) := Infinite.of_injective _ (O.constantActor_inj eS eT)
  exact Set.infinite_coe_iff.mp hi

theorem designated_disjoint_labels : Disjoint (range (O.designated eS eT)) (range (O.labActor eS eT)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨l,h⟩
  have he := congrArg Subtype.val h
  have hi : (sumSet (rowActor label seed t z.1 z.2) (∅ : Set Height)).Infinite :=
    sumSet_infinite_left (rowActor_infinite label seed t z.1 z.2)
  have he' : (0:ℤ)=(-1:ℤ) := lift_eq_level (hi.image eT.injective.injOn).nonempty he.symm
  omega

end OuterData
end PullbackSpectrumMAD
