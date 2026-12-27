import Formalizations.CHBracket.GuardTable
import Formalizations.CHBracket.LocalCert

/-!
# A ground test for an offered continuation

A request contains the cut ordinal, the protected finite set and
depth, the condition being extended, the prescribed base and the
requested Boolean event. Both the success test and the choice of a
ground witness are fixed before selecting the hull.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} [OrderBot (Stage κ)]

abbrev Request (κ : Cardinal.{0}) [OrderBot (Stage κ)] :=
  (WithTop (Stage κ) × Guard (Stage κ)) × (P κ × P κ) × B κ

def Solves (v : Request κ) (z : P κ) :=
  prefixPlan v.1.1 z = v.2.1.2 ∧ Plan.Pure v.1.2 v.2.1.1 z ∧ cone z ≤ v.2.2

def solvable (v : Request κ) := ∃ z, Solves v z

def solution (v : Request κ) : P κ := if h : solvable v then h.choose else ⊤

theorem solves (v : Request κ) (h : solvable v) : Solves v (solution v) := by
  rw [solution,dite_eq_left h]
  exact h.choose_spec

namespace Hull
variable (M : Hull κ)

class Requests (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  inserted : M.Allows₂ (fun (i : Stage κ) (s : Finset (Stage κ)) => insert i s)
  guard : M.Allows₂ (@Prod.mk (Finset (Stage κ)) ℕ)
  pairL : M.Allows₂ (@Prod.mk (WithTop (Stage κ)) (Guard (Stage κ)))
  pairP : M.Allows₂ (@Prod.mk (P κ) (P κ))
  pairB : M.Allows₂ (@Prod.mk (P κ × P κ) (B κ))
  pairR : M.Allows₂ (@Prod.mk (WithTop (Stage κ) × Guard (Stage κ)) ((P κ × P κ) × B κ))
  sol : M.Allows (solution (κ := κ))
  test : M.Allows (solvable (κ := κ))

omit [OrderBot (Stage κ)] in
include M in
theorem finset_size : #(Finset (Stage κ)) ≤ κ := by
  have : Infinite (Stage κ) := infinite_iff.mpr (M.unc.le.trans_eq (mk_ord_toType κ).symm)
  rw [mk_finset_of_infinite,mk_ord_toType]

theorem requests [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.Requests (κ := κ) := by
  have h := M.inaccessible
  have s := (mk_ord_toType κ).le
  have f := M.finset_size
  have n := (mk_nat.trans_lt M.unc).le
  have p := M.iteration_size
  have b := M.algebra_size
  have l := size_pair h M.height_size (size_pair h f n)
  have a := size_pair h p p
  have c := size_pair h a b
  have r : #(Request κ) ≤ κ := size_pair h l c
  filter_upwards [fine_map₂ h s f (fun i s => insert i s),fine_pair h f n,
    fine_pair h M.height_size (size_pair h f n),fine_pair h p p,fine_pair h a b,
    fine_pair h l c,fine_map h r solution,fine_map h r solvable] with N a b c d e f g k
  exact ⟨a,b,c,d,e,f,g,k⟩

variable [M.Prepared] [M.Requests]

theorem image_good (S : Finset M.W) :
    M.Good (fun j => S.image (M.component j)) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.image_empty] using M.fixed (∅ : Finset (Stage κ))
  | @insert a S _ ih =>
    simpa only [Finset.image_insert] using Requests.inserted (M.component_good a) ih

theorem guard_good (g : Guard M.Later) : M.Good (M.guardAt g) :=
  Requests.guard (M.image_good (M.guards g)) (M.fixed g.2)

variable [M.Levels]

def requestAt (q : M.Star) (g : Guard M.Later) (j : Stage κ) (a : P κ) (b : B κ) : Request κ :=
  ((M.level ⊥ j,M.guardAt g j),(M.sample q j,a),b)

theorem request_grid (q : M.Star) (g : Guard M.Later) {a : Stage κ → P κ}
    {b : Stage κ → Stage κ → B κ} (x : M.Good a) (y : M.Grid b) :
    M.Grid (fun i j => M.requestAt q g j (a i) (b i j)) :=
  Requests.pairR.grid (Requests.pairL.grid (M.level_good ⊥).secondCol (M.guard_good g).secondCol)
    (Requests.pairB.grid (Requests.pairP.grid (M.sample_good q).secondCol x.firstCol) y)

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
