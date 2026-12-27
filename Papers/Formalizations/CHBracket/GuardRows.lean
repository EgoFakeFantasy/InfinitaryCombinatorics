import Formalizations.CHBracket.StarTables
import Formalizations.CHBracket.Requests

/-!
# Uniform presentations of protected coordinates

A single table suffices for all finite guards in a covered set, even
when their cardinalities and protection depths have no common bound.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I : Type} [OrderBot (Stage κ)]

class FiniteLists (M : Hull κ) : Prop where
  take : M.Allows₂ (fun (v : ℕ → Stage κ) (n : ℕ) => (Finset.range n).image v)

omit [OrderBot (Stage κ)] in
theorem finiteLists (M : Hull κ) : ∀ᶠ N in fine M.inaccessible, N.FiniteLists := by
  have h := M.inaccessible
  have a := (mk_ord_toType κ).le
  have l := M.function_size (mk_nat.trans_lt M.unc) a
  filter_upwards [fine_map₂ h l (mk_nat.trans_le M.unc.le)
    (fun (v : ℕ → Stage κ) (n : ℕ) => (Finset.range n).image v)] with N t
  exact ⟨t⟩

theorem finiteArray {A : Type} [DecidableEq A] {D : Set A} {a : A} (p : a ∈ D)
    (s : Finset A) (h : ∀ x ∈ s, x ∈ D) :
    ∃ f : ℕ → A, (∀ n, f n ∈ D) ∧ (Finset.range s.card).image f = s := by
  let e := s.equivFin
  let f (n : ℕ) := if u : n < s.card then (e.symm ⟨n,u⟩).val else a
  refine ⟨f,fun n => ?_,?_⟩
  · unfold f
    split
    · exact h _ (Subtype.property _)
    exact p
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [show f n = _ from dite_eq_left (Finset.mem_range.mp hn)]
    exact Subtype.property _
  intro m
  let r := e ⟨x,m⟩
  refine ⟨r.val,Finset.mem_range.mpr r.isLt,?_⟩
  simp only [f,dite_eq_left r.isLt,Fin.eta,r,Equiv.symm_apply_apply]

variable [M.Prepared] [M.Arrays] [M.Requests] [M.FiniteLists]

theorem guard_rows {D : Set M.W} {g : I → Guard M.Later}
    (d : Covered D) (p : (⊥ : M.W) ∈ D)
    (h : ∀ i, ∀ x ∈ (g i).1, x.val ∈ D) :
    M.Represented (fun i => M.guardAt (g i)) := by
  have mem (i : I) : ∀ x ∈ M.guards (g i), x ∈ D := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact h i z hz
  choose f hf eq using fun i => finiteArray p _ (mem i)
  have u : M.Represented (fun i j n => M.component j (f i n)) :=
    Represented.tuples (fun n => d.rows (fun i => f i n) (fun i => hf i n))
  have k := u.map₂ (g := fun (v : ℕ → Stage κ) (n : ℕ) => (Finset.range n).image v)
    (Arrays.nat.constants (fun i => (M.guards (g i)).card)).rep (FiniteLists.take (M := M))
  have v := k.map₂ (g := Prod.mk) (Arrays.nat.constants (fun i => (g i).2)).rep
    (Requests.guard (M := M))
  refine v.congr fun i => Eventually.of_forall fun j => ?_
  change (_,_) = M.guardAt (g i) j
  unfold guardAt
  conv => rhs; rw [← eq i,Finset.image_image]
  rfl

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
