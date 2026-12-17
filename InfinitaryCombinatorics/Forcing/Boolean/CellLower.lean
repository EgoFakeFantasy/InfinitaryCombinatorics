import InfinitaryCombinatorics.Forcing.Boolean.Cells

/-! The reaping lower bound splits every cell of a smaller independent
family at once. The external index set of possible pairs of finite parts
is small even when its internal family is mixed. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

variable (M : Structure.{1}) in
set_predicate CutsCell_d / cutsCell_m (w s p q) in M :=
  ⟪∀ c, cell_sat_l(w,p,q,c) → large_sat_l(w,c) → cuts_sat_l(w,c,s)⟫

theorem part_pairs_bound (J : Type) :
    #(Finset J × Finset J) ≤ max ℵ₀ #J := by
  have l : #(Finset J) ≤ max ℵ₀ #J := by
    cases finite_or_infinite J with
    | inl f => exact (mk_lt_aleph0_iff.mpr inferInstance).le.trans (le_max_left _ _)
    | inr i => rw [mk_finset_of_infinite]; exact le_max_right _ _
  rw [mk_prod,lift_id]
  exact (mul_le_mul' l l).trans_eq (mul_eq_self (le_max_left _ _))

namespace Point
variable (U : Point B) {J : Type}

theorem all_parts (g : J → Name B)
    {p : Name B → Name B → B} {R : (V : Point B) → V.model.Domain → V.model.Domain → Prop}
    (read : ∀ a b, Reads (p a b) (fun V => R V (V.proj a) (V.proj b)))
    (h : ∀ (V : Point B) (i j : Finset J), R V (V.proj (part g i)) (V.proj (part g j))) :
    ∀ a, U.model.mem a (U.proj (family (part g))) →
      ∀ b, U.model.mem b (U.proj (family (part g))) → R U a b := by
  have r := Reads.allOf (part g) (p := fun a => ⨅ j, p a (part g j))
    (R := fun V a => ∀ b, V.model.mem b (V.proj (family (part g))) → R V a b)
    fun a => Reads.allOf (part g) (p := p a) (R := fun V => R V (V.proj a)) (read a)
  exact (r U).mp (U.mono U.top (le_iInf fun i => le_iInf fun j =>
    le_of_points fun V _ => (read _ _ V).mpr (h V i j)))

theorem below_indep {κ : Cardinal} (big : ℵ₀ < κ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (g : J → Name B) (small : #J < κ) :
    BelowIndep_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro F size maximal
  obtain ⟨t,cover⟩ := U.small_cover F g size
  let c (i : Finset J × Finset J) := real (cellBits t i.1 i.2)
  have less := (part_pairs_bound J).trans_lt (max_lt big small)
  obtain ⟨s,_,hs⟩ := r.2 _ less (fun i => completeBits (c i)) (fun i => complete_infinite _)
  have all := U.all_parts t
    (p := fun a b => value (((args a b).push (real s)).push naturals)
      (cutsCell_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
    (R := fun V => CutsCell_d V.model (V.proj naturals) (V.proj (real s))) (by
      intro a b V
      rw [← V.truth,cutsCell_sat_l]
      rfl) (by
      intro V i j x spec large
      have e : x = V.proj (c (i,j)) := V.cell_unique spec (V.cell_spec t i j)
      rw [e] at large ⊢
      rw [V.complete_eq _ (V.real_subset _) large]
      apply (cuts_reads _ _ V).mp
      rw [bits_real,bits_real,hs (i,j)]
      exact V.top)
  apply maximal.2 _ (U.real_subset s)
  intro a b ha hb sep x spec
  obtain ⟨y,hy,large⟩ := maximal.1.2 a b ha hb sep
  have e := U.cell_unique hy spec
  rw [e] at large
  exact all a (U.part_mem t cover ha) b (U.part_mem t cover hb) x spec large

end Point
end InfinitaryCombinatorics.Forcing.Boolean
