import Formalizations.CHBracket.CoordinateTables

/-!
# Restricting a coordinate set to a countable list

Intersect a common, possibly large, control set with a countable one.
The intersection still determines all outputs on its coordinates.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Controls
variable {Λ : Type} [LinearOrder Λ] [OrderBot Λ] {p : Iter Λ} {S T : Set Λ}

omit [LinearOrder Λ] [OrderBot Λ] in
theorem splice {x y : A Λ} (e : EqOn x y (S ∩ T)) :
    ∃ z : A Λ, EqOn x z S ∧ EqOn z y T := by
  refine ⟨fun i => if i ∈ S then x i else y i,fun i hi => ?_,fun i hi => ?_⟩
  · simp only [ite_eq_left hi]
  by_cases s : i ∈ S
  · exact (ite_eq_left s).trans (e ⟨s,hi⟩)
  exact ite_eq_right s

theorem inter (s : Controls p S) (t : Controls p T) : Controls p (S ∩ T) where
  zero := ⟨s.zero,t.zero⟩
  supp _ h := ⟨s.supp h,t.supp h⟩
  outputs x y e i hi := by
    obtain ⟨z,a,b⟩ := splice e
    exact (s.outputs _ _ a hi.1).trans (t.outputs _ _ b hi.2)
  payments x y e i ν := by
    obtain ⟨z,a,b⟩ := splice e
    exact (s.payments _ _ a i ν).trans (t.payments _ _ b i ν)
  values i ν x := ⟨s.values i ν x,t.values i ν x⟩

theorem list (s : Controls p S) : ∃ a : ℕ → Λ, (∀ n, a n ∈ S) ∧ Controls p (range a) := by
  let T := range (listOf p)
  have h := s.inter (recorded p)
  have c : (S ∩ T).Countable := (countable_range _).mono inter_subset_right
  obtain ⟨a,e⟩ := c.exists_eq_range ⟨_,h.zero⟩
  refine ⟨a,fun n => ?_,e ▸ h⟩
  exact (show a n ∈ S ∩ T from e.symm ▸ mem_range_self n).1

end Controls

namespace Hull
variable (M : Hull κ) [OrderBot (Stage κ)]

class Codes (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  ground : M.Enumerates (P κ)
  applyList : M.Allows₂ (fun (u : P κ × (ℕ → Stage κ)) s => relocate u.1 u.2 s)
  product : M.Allows₂ (@Prod.mk (P κ) (ℕ → Stage κ))

theorem codes : ∀ᶠ N in fine M.inaccessible, N.Codes := by
  have a := M.iteration_size
  have l := M.function_size (mk_nat.trans_lt M.unc) (mk_ord_toType κ).le
  have h := M.inaccessible
  filter_upwards [enumerates h a,
    fine_map₂ h (size_pair h a l) l (fun u s => relocate u.1 u.2 s),
    fine_pair h a l] with N a c d
  exact ⟨a,c,d⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
