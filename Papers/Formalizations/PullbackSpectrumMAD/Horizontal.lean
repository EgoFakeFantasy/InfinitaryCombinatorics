import Formalizations.PullbackSpectrumMAD.InnerData

namespace PullbackSpectrumMAD
open Set

def horizontalTarget (j : ℤ) : Target ≃ Target :=
  Equiv.sumCongr (rowShift j) (horizontalHeight j)

theorem horizontalTarget_sum (j : ℤ) (a : Set Row) (u : Set Height) :
    horizontalTarget j '' sumSet a u = sumSet (rowShift j '' a) (horizontalHeight j '' u) := by
  ext x
  cases x with
  | inl x =>
    rw [inl_mem_sumSet]
    constructor
    · rintro ⟨y,hy,he⟩
      cases y with
      | inl y => exact ⟨y,inl_mem_sumSet.mp hy,Sum.inl.inj he⟩
      | inr y => cases he
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Sum.inl y,inl_mem_sumSet.mpr hy,rfl⟩
  | inr x =>
    rw [inr_mem_sumSet]
    constructor
    · rintro ⟨y,hy,he⟩
      cases y with
      | inl y => cases he
      | inr y => exact ⟨y,inr_mem_sumSet.mp hy,Sum.inr.inj he⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Sum.inr y,inr_mem_sumSet.mpr hy,rfl⟩

theorem horizontalHeight_inverse (j : ℤ) (u : Set Height) :
    horizontalHeight (-j) '' (horizontalHeight j '' u) = u := by
  rw [image_image]
  have h : (fun x => horizontalHeight (-j) (horizontalHeight j x)) = id := by
    funext x
    rcases x with ⟨⟨r,s⟩,n⟩
    simp [horizontalHeight,rowShift]
  rw [h,image_id]

theorem horizontalRow_inverse (j : ℤ) (u : Set Row) :
    rowShift (-j) '' (rowShift j '' u) = u := by
  rw [image_image]
  have h : (fun x => rowShift (-j) (rowShift j x)) = id := by
    funext x
    rcases x with ⟨r,s⟩
    simp [rowShift]
  rw [h,image_id]

theorem horizontalTarget_inverse (j : ℤ) (u : Set Target) :
    horizontalTarget (-j) '' (horizontalTarget j '' u) = u := by
  rw [image_image]
  have h : (fun x => horizontalTarget (-j) (horizontalTarget j x)) = id := by
    funext x
    rcases x with x|x
    · rcases x with ⟨r,s⟩
      simp [horizontalTarget,rowShift]
    · rcases x with ⟨⟨r,s⟩,n⟩
      simp [horizontalTarget,horizontalHeight,rowShift]
  rw [h,image_id]

theorem horizontalTarget_comp (j k : ℤ) (x : Target) :
    horizontalTarget j (horizontalTarget k x) = horizontalTarget (k+j) x := by
  rcases x with x|x
  · rcases x with ⟨r,s⟩
    simp [horizontalTarget,rowShift,add_assoc]
  · rcases x with ⟨⟨r,s⟩,n⟩
    simp [horizontalTarget,horizontalHeight,rowShift,add_assoc]

theorem horizontalTarget_zero (x : Target) : horizontalTarget 0 x = x := by
  rcases x with x|x
  · rcases x with ⟨r,s⟩
    simp [horizontalTarget,rowShift]
  · rcases x with ⟨⟨r,s⟩,n⟩
    simp [horizontalTarget,horizontalHeight,rowShift]

namespace InnerData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
    (W : InnerData label seed t)

theorem Cshift (j : ℤ) {a : Set Row} (ha : a ∈ W.C) : rowShift j '' a ∈ W.C :=
  W.Cinv a ha j

theorem Dshift (j : ℤ) {a : Set Row} (ha : a ∈ W.D) : rowShift j '' a ∈ W.D :=
  distinguished_inv label seed t a ha j

theorem Eshift (j : ℤ) {a : Set Height} (ha : a ∈ W.E) :
    horizontalHeight j '' a ∈ W.E :=
  horizontalHeight_family (fun n => by
    by_cases h : n=0
    · subst n; simpa using W.Cinv
    · simpa [heightAt,h] using W.C'inv) W.Vinv j ha

theorem Cdiff_shift (j : ℤ) {a : Set Row} (ha : a ∈ W.C \ W.D) :
    rowShift j '' a ∈ W.C \ W.D := by
  refine ⟨W.Cshift j ha.1,?_⟩
  intro h
  have h' := W.Dshift (-j) h
  rw [horizontalRow_inverse] at h'
  exact ha.2 h'

theorem glued_shift (j : ℤ) (u : Set Height) :
    horizontalTarget j '' glued W.C W.D u = glued W.C W.D (horizontalHeight j '' u) := by
  classical
  unfold glued
  rw [horizontalTarget_sum]
  congr 1
  by_cases h : u ∈ heightLift 0 '' (W.C \ W.D)
  · obtain ⟨a,ha,rfl⟩ := h
    rw [gluePart_at ha,horizontalHeight_level]
    exact (gluePart_at (W.Cdiff_shift j ha)).symm
  · have hn : horizontalHeight j '' u ∉ heightLift 0 '' (W.C \ W.D) := by
      rintro ⟨a,ha,he⟩
      apply h
      refine ⟨rowShift (-j) '' a,W.Cdiff_shift (-j) ha,?_⟩
      have h' := congrArg (fun x => horizontalHeight (-j) '' x) he
      rw [horizontalHeight_inverse,horizontalHeight_level] at h'
      exact h'
    simp [gluePart_empty_of_not h,gluePart_empty_of_not hn]

theorem Tshift (j : ℤ) {a : Set Target} (ha : a ∈ W.T) :
    horizontalTarget j '' a ∈ W.T := by
  rcases ha with ⟨b,hb,rfl⟩|⟨u,hu,rfl⟩
  · exact Or.inl ⟨rowShift j '' b,W.Dshift j hb,by rw [horizontalTarget_sum,image_empty]⟩
  · exact Or.inr ⟨horizontalHeight j '' u,W.Eshift j hu,(W.glued_shift j u).symm⟩

theorem rowOnly_shift_iff (j k : ℤ) (u : Set Height) :
    RowOnly k (horizontalHeight j '' u) ↔ RowOnly (k-j) u := by
  constructor
  · intro h x hx
    have hr := h (horizontalHeight j x) ⟨x,hx,rfl⟩
    change x.1.1+j=k at hr
    omega
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change y.1.1+j=k
    have hr := h y hy
    omega

end InnerData
end PullbackSpectrumMAD
