import Formalizations.CHBracket.ClosedLift
import Formalizations.CHBracket.RowFamilies

/-!
# Coding simultaneous incidence for fewer than κ pieces

A collection of pieces gives one operation on the bits of the
selector. We request that operation for every sequence of parameters
of length less than κ. Regularity and the strong limit property bound
the number of these operations by κ.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

abbrev PieceLists (κ : Cardinal.{0}) [OrderBot (Stage κ)] :=
  Σ i : Stage κ, Iio i → B κ × Signal (B κ)

def incidenceValue (F : Set (X × Z)) (u : PieceLists κ) (z : Bits (B κ)) :=
  ⨆ j, (u.2 j).1 ⊓ meetsGraph (u.2 j).2 z F

class Incidences (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  names : M.Enumerates (PieceLists κ)
  collect : ∀ F, M.Allows₂ (incidenceValue (κ := κ) F)

theorem incidences [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.Incidences (κ := κ) := by
  have p : #(Set (X × Z)) < κ := by
    rw [mk_set]; exact M.limit.isStrongPrelimit (M.prod_small M.x_size M.z_size)
  have b := size_pair M.inaccessible M.algebra_size M.signal_size
  have size : #(PieceLists κ) ≤ κ := by
    rw [PieceLists,mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ?_
    rw [mk_ord_toType]
    exact (mul_le_mul_right (ciSup_le' fun i => M.function_size (initial i) b) _).trans_eq
      (mul_eq_self M.unc.le)
  have ne : Nonempty (PieceLists κ) := ⟨⟨⊥,fun _ => (⊤,default)⟩⟩
  have u : ∀ᶠ N in fine M.inaccessible, ∀ F, N.Allows₂ (incidenceValue (κ := κ) F) :=
    fine_all _ p.le fun _ => fine_map₂ _ size M.bits_size _
  filter_upwards [enumerates M.inaccessible size,u] with N t a
  exact ⟨t,a⟩

theorem listed_incidence [M.Incidences] {I : Type} {Y : I → Type} (small : ∀ a, #(Y a) < κ)
    (v : ∀ a, Y a → B κ × Signal (B κ)) (F : Set (X × Z)) {z : Stage κ → Bits (B κ)}
    (h : M.Good z) :
    M.Listed (fun a i => ⨆ j, (v a j).1 ⊓ meetsGraph (v a j).2 (z i) F) := by
  choose t u using fun a => enumeration (small a)
  let e := fun a => (u a).some
  let w (a : I) : PieceLists κ := ⟨t a,v a ∘ e a⟩
  have l := ((Incidences.names (M := M)).constants w).map₂ (g := incidenceValue F)
    h.repeated (Incidences.collect (M := M) F)
  have eq (a : I) (i : Stage κ) : incidenceValue F (w a) (z i) =
      ⨆ j, (v a j).1 ⊓ meetsGraph (v a j).2 (z i) F :=
    (e a).iSup_comp (g := fun j => (v a j).1 ⊓ meetsGraph (v a j).2 (z i) F)
  simpa only [eq] using l

theorem meet_rows [M.Prepared] [M.Basic] {I : Type} {v : I → Stage κ → B κ}
    (size : #I < κ) (h : M.Listed v) :
    M.H (fun i => ⨅ j, v j i) = ⨅ j, M.H (v j) := by
  refine le_antisymm (le_iInf fun j => M.respects (Eventually.of_forall fun _ => iInf_le _ j))
    (order_on_cones fun p a => M.write ?_)
  have s := (M.sample_good p).repeated.map₂ (g := fun r b => cone r ≤ b) h (Basic.below (M := M))
  exact (s.inter size fun j => (M.read _ (h.good j)).mp (a.trans (iInf_le _ j))).mono
    fun _ e => le_iInf e

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
