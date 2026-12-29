import Formalizations.PullbackSpectrumMAD.OuterGeometry

namespace PullbackSpectrumMAD
open Set

noncomputable def outerA (eT : Target ≃ ℕ) (j : ℤ) (x : Outer) : Outer :=
  if x.1 = 0 then (x.1,eT (horizontalTarget j (eT.symm x.2))) else x

theorem outerA_fst (eT : Target ≃ ℕ) (j : ℤ) (x : Outer) : (outerA eT j x).1 = x.1 := by
  simp [outerA]; split <;> rfl

theorem outerA_comp (eT : Target ≃ ℕ) (j k : ℤ) (x : Outer) :
    outerA eT j (outerA eT k x) = outerA eT (k+j) x := by
  by_cases h : x.1=0
  · simp [outerA,h,horizontalTarget_comp]
  · simp [outerA,h]

theorem outerA_zero (eT : Target ≃ ℕ) (x : Outer) : outerA eT 0 x = x := by
  by_cases h : x.1=0
  · simp [outerA,h,horizontalTarget_zero]
    exact Prod.ext h.symm rfl
  · simp [outerA,h]

noncomputable def outerAEquiv (eT : Target ≃ ℕ) (j : ℤ) : Outer ≃ Outer where
  toFun := outerA eT j
  invFun := outerA eT (-j)
  left_inv x := by rw [outerA_comp,add_neg_cancel,outerA_zero]
  right_inv x := by rw [outerA_comp,neg_add_cancel,outerA_zero]

theorem outerA_nat_pow (eT : Target ≃ ℕ) (n : ℕ) :
    outerA eT (n : ℤ) = (outerA eT 1)^[n] := by
  funext x
  induction n with
  | zero => simp [outerA_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih,outerA_comp]
    norm_cast

theorem outerA_neg_pow (eT : Target ≃ ℕ) (n : ℕ) :
    outerA eT (-(n : ℤ)) = (outerA eT (-1))^[n] := by
  funext x
  induction n with
  | zero => simp [outerA_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih,outerA_comp]
    congr 1
    omega

noncomputable def outerB (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (x : Outer) : Outer :=
  (x.1+1,if x.1 = -1 then eT (transition 0 (eS.symm x.2)) else x.2)

theorem outerB_injective (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) :
    Function.Injective (outerB eS eT) := by
  intro x y e
  have hfst : x.1=y.1 := by
    have h := congrArg Prod.fst e
    change x.1+1=y.1+1 at h
    omega
  have hh := congrArg Prod.snd e
  by_cases h : x.1 = -1
  · have hy : y.1 = -1 := hfst ▸ h
    simp [outerB,h,hy] at hh
    exact Prod.ext hfst (eS.symm.injective (transition_inj 0 hh))
  · have hy : y.1 ≠ -1 := hfst ▸ h
    simp [outerB,h,hy] at hh
    exact Prod.ext hfst hh

noncomputable def outerF (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (n : ℕ) : Outer → Outer :=
  outerA eT n ∘ outerB eS eT ∘ outerA eT (- (n : ℤ))

theorem outerF_injective (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (n : ℕ) :
    Function.Injective (outerF eS eT n) :=
  (outerAEquiv eT n).injective.comp ((outerB_injective eS eT).comp (outerAEquiv eT (-(n : ℤ))).injective)

theorem outerF_conjugate (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (n : ℕ) :
    outerF eS eT n = (outerA eT 1)^[n] ∘ outerB eS eT ∘ (outerA eT (-1))^[n] := by
  rw [outerF,outerA_nat_pow,outerA_neg_pow]

theorem outerB_preimage_nonzero (eS : Source ≃ ℕ) (eT : Target ≃ ℕ)
    {j : ℤ} (hj : j≠0) (a : Set ℕ) :
    outerB eS eT ⁻¹' outerLift j a = outerLift (j-1) a := by
  ext x
  change outerB eS eT x ∈ outerLift j a ↔ x ∈ outerLift (j-1) a
  rw [mem_outerLift,mem_outerLift]
  by_cases h : x.1 = -1
  · have hn : x.1+1 ≠ j := by omega
    have hn' : x.1 ≠ j-1 := by omega
    have hn'' : (-1 : ℤ) ≠ j-1 := by omega
    simp [outerB,h,hn'',Ne.symm hj]
  · simp [outerB,h]
    omega

theorem outerB_preimage_zero (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (a : Set Target) :
    outerB eS eT ⁻¹' outerLift 0 (eT '' a) =
      outerLift (-1) (eS '' (transition 0 ⁻¹' a)) := by
  ext x
  change outerB eS eT x ∈ outerLift 0 (eT '' a) ↔ x ∈ outerLift (-1) (eS '' (transition 0 ⁻¹' a))
  rw [mem_outerLift,mem_outerLift]
  by_cases h : x.1=-1
  · simp [outerB,h]
  · have hn : x.1+1 ≠ 0 := by omega
    simp [outerB,h,hn]

theorem outerB_preimage_trans (eS : Source ≃ ℕ) (eT : Target ≃ ℕ) (a : Set Outer) :
    outerB eS eT ⁻¹' trimOuter a =
      ((horizontalAction ℕ).act (-1) '' a) \ Prod.fst ⁻¹' {-1} := by
  ext x
  change outerB eS eT x ∈ trimOuter a ↔ x ∈ _ \ _
  by_cases h : x.1=-1
  · simp [trimOuter,outerB,h]
  · constructor
    · intro hx
      have ha : (x.1+1,x.2) ∈ a := by simpa [trimOuter,outerB,h] using hx.1
      exact ⟨⟨(x.1+1,x.2),ha,by rcases x with ⟨j,n⟩; simp [horizontalAction]⟩,h⟩
    · rintro ⟨⟨y,hy,he⟩,hn⟩
      have hy' : y = (x.1+1,x.2) := by
        apply Prod.ext
        · have hp := congrArg Prod.fst he
          change y.1 + (-1 : ℤ) = x.1 at hp
          omega
        · have hp := congrArg Prod.snd he
          change y.2 = x.2 at hp
          exact hp
      refine ⟨?_,?_⟩
      · simpa [outerB,h,hy'] using hy
      · change (outerB eS eT x).1 ≠ 0
        simp [outerB]
        omega

theorem outerA_image_lift_nonzero (eT : Target ≃ ℕ) (k : ℤ) {j : ℤ} (hj : j≠0) (a : Set ℕ) :
    outerA eT k '' outerLift j a = outerLift j a := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hy' := (mem_outerLift.mp hy).1
    simpa [outerA,hy',hj] using hy
  · intro hx
    exact ⟨x,hx,by simp [outerA,(mem_outerLift.mp hx).1,hj]⟩

theorem outerA_image_lift_zero (eT : Target ≃ ℕ) (k : ℤ) (a : Set Target) :
    outerA eT k '' outerLift 0 (eT '' a) =
      outerLift 0 (eT '' (horizontalTarget k '' a)) := by
  unfold outerLift
  rw [image_image,image_image,image_image,image_image]
  congr 1
  funext x
  simp [outerA]

theorem outerA_image_trim (eT : Target ≃ ℕ) (k : ℤ) (a : Set Outer) :
    outerA eT k '' trimOuter a = trimOuter a := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hyn : y.1≠0 := hy.2
    simpa [outerA,hyn] using hy
  · intro hx
    have hxn : x.1≠0 := hx.2
    exact ⟨x,hx,by simp [outerA,hxn]⟩

theorem outerA_image_injective (eT : Target ≃ ℕ) (k : ℤ) :
    Function.Injective (Set.image (outerA eT k)) := (outerAEquiv eT k).injective.image_injective

end PullbackSpectrumMAD
