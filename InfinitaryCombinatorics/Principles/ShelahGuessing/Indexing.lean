import InfinitaryCombinatorics.Principles.ShelahGuessing.Tables

/-! # Enumerating small lists on a club of closure points -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u
variable {μ : Cardinal.{u}}

/-- A simultaneous strict bound on the images of all earlier indices. -/
theorem closure_club (hr : μ.IsRegular) (hu : ℵ₀ < μ)
    (A : Point μ → Set (Point μ)) (ha : ∀ x, #(A x) < μ) :
    ∃ C : Set (Point μ), IsClub C ∧ ∀ γ ∈ C, ∀ x < γ, A x ⊆ Iio γ := by
  have hc : Order.cof (Point μ) = μ := (cof_toType _).trans hr.cof_ord
  have hs (x) : ¬ IsCofinal (A x) := fun h =>
    (ha x).not_ge (hc.ge.trans (Order.cof_le h))
  choose b hb using fun x => not_isCofinal_iff.mp (hs x)
  have hd := diagonalClubHypothesis_of_small_initial_segments (hu.trans_eq hc.symm).ne'
    (smallInitialSegments_ord_toType_of_isRegular hr)
  refine ⟨_,hd (fun x => Ici (b x)) (fun x => PcfProject.isClub_Ici _),?_⟩
  exact fun γ hγ x hx y hy => (hb x y hy).trans_le (hγ x hx)

/-- A single μ-sequence of countably infinite sets. Every countably
infinite entry supplied strictly before a closure point is assigned an
index strictly before it. Other entries impose no obligation. -/
theorem enumerate_lists (hr : μ.IsRegular) (hu : ℵ₀ < μ)
    (F : Point μ → Set (Set (Point μ))) (hf : ∀ x, #(F x) < μ) :
    ∃ (D : Point μ → Set (Point μ)) (C : Set (Point μ)),
      (∀ x, #(D x) = ℵ₀) ∧ IsClub C ∧
      ∀ γ ∈ C, ∀ x < γ, ∀ t ∈ F x, #t = ℵ₀ → ∃ i < γ, D i = t := by
  let P := ⋃ x, F x
  have hp : #P ≤ μ := union_le hu.le (mk_ord_toType _).le (fun x => (hf x).le)
  obtain ⟨e⟩ := (show Nonempty (P ↪ Point μ) from hp.trans_eq (mk_ord_toType _).symm)
  obtain ⟨d,hd⟩ := le_mk_iff_exists_set.mp
    (show ℵ₀ ≤ #(Point μ) from hu.le.trans_eq (mk_ord_toType _).symm)
  let Y := {t : Set (Point μ) // #t = ℵ₀}
  let base : Y := ⟨d,hd⟩
  let read (t : P) : Y := if h : #t.val = ℵ₀ then ⟨t.val,h⟩ else base
  let D := Function.extend e read (fun _ => base)
  let code (x : Point μ) (t : F x) : Point μ :=
    e ⟨t.val,mem_iUnion.mpr ⟨x,t.property⟩⟩
  obtain ⟨C,hC,hcl⟩ := closure_club hr hu (fun x => range (code x))
    (fun x => mk_range_le.trans_lt (hf x))
  refine ⟨fun x => (D x).val,C,fun x => (D x).property,hC,?_⟩
  intro γ hγ x hx t ht hsize
  let q : F x := ⟨t,ht⟩
  let p : P := ⟨t,mem_iUnion.mpr ⟨x,ht⟩⟩
  refine ⟨code x q,hcl γ hγ x hx (mem_range_self q),?_⟩
  have he : D (e p) = read p := e.injective.extend_apply _ _ _
  change (D (e p)).val = t
  rw [he]
  simp only [read,p,hsize,dite_true]

end InfinitaryCombinatorics.ShelahGuessing
