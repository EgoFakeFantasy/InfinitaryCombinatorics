import Formalizations.CHBracket.Chain
import Formalizations.CHBracket.RowEvents

/-!
# Boolean events on represented preorders

The extension is a total Boolean homomorphism. Exactness for a
given event is proved separately, by exhibiting refinements in the
chosen collection of representatives.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} {M : Hull κ} {Q R : Type} [Preorder Q] [Preorder R]

structure Presentation (M : Hull κ) (Q R : Type) [Preorder Q] [Preorder R] where
  row : Q → Stage κ → R
  order : ∀ {p q}, p ≤ q ↔ ∀ᶠ i in M.U, row p i ≤ row q i

namespace Presentation
variable (T : Presentation M Q R)

def table : Set (Q × (Stage κ → Completion R)) :=
  {z | ∀ᶠ i in M.U, cone (T.row z.1 i) ≤ z.2 i}

theorem valid : FilterTable T.table where
  one _ := Eventually.of_forall fun _ => le_top
  proper p h := by
    obtain ⟨_,u⟩ := Eventually.exists h
    exact cone_pos _ (bot_unique u)
  down l h := ((T.order.mp l).and h).mono fun _ u => (cone_mono u.1).trans u.2
  up le h := Eventually.mono h fun i e => e.trans (le i)
  meet x y := (Eventually.and x y).mono fun _ e => le_inf e.1 e.2

def lift : BoundedLatticeHom (Stage κ → Completion R) (Completion Q) :=
  T.valid.extension.choose

theorem write {p : Q} {v : Stage κ → Completion R}
    (l : ∀ᶠ i in M.U, cone (T.row p i) ≤ v i) : cone p ≤ T.lift v :=
  T.valid.extension.choose_spec _ _ l

def ExactOn (v : Stage κ → Completion R) : Prop :=
  ∀ p, (p,v) ∉ T.table → ∃ q ≤ p, (q,vᶜ) ∈ T.table

theorem read (p : Q) {v : Stage κ → Completion R} (ok : T.ExactOn v) :
    cone p ≤ T.lift v ↔ ∀ᶠ i in M.U, cone (T.row p i) ≤ v i := by
  refine ⟨fun h => ?_,T.write⟩
  by_contra bad
  obtain ⟨q,l,u⟩ := ok p bad
  have both := le_inf ((cone_mono l).trans h) (T.write (v := vᶜ) u)
  rw [map_compl',inf_compl_eq_bot] at both
  exact cone_pos _ (bot_unique both)

theorem respects {a b : Stage κ → Completion R} (l : ∀ᶠ i in M.U, a i ≤ b i) :
    T.lift a ≤ T.lift b := by
  let u (i : Stage κ) : Completion R := if a i ≤ b i then ⊤ else ⊥
  have full : T.lift u = ⊤ := top_unique (order_on_cones fun p _ => T.write
    (l.mono fun i e => by rw [show u i = ⊤ from ite_eq_left e]; exact le_top))
  have h : a ⊓ u ≤ b := fun i => by
    change a i ⊓ (if a i ≤ b i then ⊤ else ⊥) ≤ b i
    split <;> simp_all only [inf_top_eq,inf_bot_eq,bot_le]
  have r := OrderHomClass.mono T.lift h
  rwa [InfHomClass.map_inf,full,inf_top_eq] at r

theorem meet {I : Type} [Countable I] (v : I → Stage κ → Completion R)
    (ok : ∀ j, T.ExactOn (v j)) :
    T.lift (fun i => ⨅ j, v j i) = ⨅ j, T.lift (v j) := by
  refine le_antisymm (le_iInf fun j => T.respects (Eventually.of_forall fun _ => iInf_le _ j))
    (order_on_cones fun p h => T.write ?_)
  exact (M.countMeet (P := fun j i => cone (T.row p i) ≤ v j i) fun j =>
    (T.read _ (ok j)).mp (h.trans (iInf_le _ j))).mono fun _ e => le_iInf e

end Presentation

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
