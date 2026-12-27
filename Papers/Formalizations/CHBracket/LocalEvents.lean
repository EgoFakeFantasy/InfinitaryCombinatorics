import Formalizations.CHBracket.UltraEvents

/-!
# Tables deciding the first family of Boolean events

All operations in this file act on the original ground forcing
or its Boolean completion. They have been fixed before choosing
a local measure.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} [OrderBot (Stage κ)]

theorem find_below (p : P κ) (b : B κ) :
    ∃ q ≤ p, ¬ cone p ≤ b → cone q ≤ bᶜ := by
  by_cases l : cone p ≤ b
  · exact ⟨_,le_rfl,fun e => (e l).elim⟩
  obtain ⟨q,u,e⟩ := below_compl l
  exact ⟨q,u,fun _ => e⟩

theorem find_common (p q : P κ) :
    ∃ r, Compatible p q → r ≤ p ∧ r ≤ q := by
  by_cases b : Compatible p q
  · obtain ⟨r,e⟩ := b
    exact ⟨r,fun _ => e⟩
  exact ⟨p,fun e => (b e).elim⟩

namespace Hull

class Basic (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  cone : M.Allows (Forcing.cone : P κ → B κ)
  sup : M.Allows₂ ((· ⊔ ·) : B κ → B κ → B κ)
  inf : M.Allows₂ ((· ⊓ ·) : B κ → B κ → B κ)
  compl : M.Allows ((·ᶜ) : B κ → B κ)
  below : M.Allows₂ (fun (p : P κ) (b : B κ) => Forcing.cone p ≤ b)
  refine : M.Allows₂ (fun (p : P κ) (b : B κ) => (find_below p b).choose)
  common : M.Allows₂ (fun (p q : P κ) => (find_common p q).choose)

variable (M : Hull κ)

theorem basic [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.Basic (κ := κ) := by
  have p := M.iteration_size
  have b := M.algebra_size
  filter_upwards [fine_map M.inaccessible p (cone : P κ → B κ),
    fine_map₂ M.inaccessible b b (· ⊔ ·),fine_map₂ M.inaccessible b b (· ⊓ ·),
    fine_map M.inaccessible b (·ᶜ),fine_map₂ M.inaccessible p b (fun p b => cone p ≤ b),
    fine_map₂ M.inaccessible p b (fun p b => (find_below p b).choose),
    fine_map₂ M.inaccessible p p (fun p q => (find_common p q).choose)] with N a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩

variable [M.Prepared] [M.Basic]

def presentation : Presentation M M.Star (P κ) := ⟨M.sample,M.order⟩

theorem exactOn {v : Stage κ → B κ} (good : M.Good v) : M.presentation.ExactOn v := by
  intro p h
  have fail := (M.dichotomy (p := fun i => cone (M.sample p i) ≤ v i)
    (Basic.below (M.sample_good p) good)).resolve_left h
  obtain ⟨q,hq⟩ := M.every _ (Basic.refine (M.sample_good p) good)
  exact ⟨q,M.order.mpr (hq.mono fun i e => e.le.trans (find_below _ _).choose_spec.1),
    (hq.and fail).mono fun i e => (cone_mono e.1.le).trans
      ((find_below _ _).choose_spec.2 e.2)⟩

abbrev H := M.presentation.lift
abbrev C := Completion M.Star

theorem read (r : M.Star) {v : Stage κ → B κ} (good : M.Good v) :
    cone r ≤ M.H v ↔ ∀ᶠ i in M.U, cone (M.sample r i) ≤ v i :=
  M.presentation.read r (M.exactOn good)

omit [M.Basic] in
theorem write {r : M.Star} {v : Stage κ → B κ}
    (l : ∀ᶠ i in M.U, cone (M.sample r i) ≤ v i) : cone r ≤ M.H v :=
  M.presentation.write l

omit [M.Basic] in
theorem respects {v w : Stage κ → B κ} (h : ∀ᶠ i in M.U, v i ≤ w i) : M.H v ≤ M.H w :=
  M.presentation.respects h

theorem represented (p : M.Star) : M.H (fun i => cone (M.sample p i)) = cone p := by
  refine le_antisymm (order_on_cones fun q h => cone_le_of_dense fun t l => ?_)
    (M.write (Eventually.of_forall fun _ => le_rfl))
  have compat : ∀ᶠ i in M.U, Compatible (M.sample t i) (M.sample p i) :=
    ((M.read t (Basic.cone (M.sample_good p))).mp ((cone_mono l).trans h)).mono fun i e =>
      cone_compat.mp (by rw [inf_eq_left.mpr e]; exact cone_pos _)
  obtain ⟨r,u⟩ := M.every _ (Basic.common (M.sample_good t) (M.sample_good p))
  have ok : ∀ᶠ i in M.U, M.sample r i ≤ M.sample t i ∧ M.sample r i ≤ M.sample p i :=
    (u.and compat).mono fun i h =>
      ⟨h.1.le.trans ((find_common _ _).choose_spec h.2).1,
        h.1.le.trans ((find_common _ _).choose_spec h.2).2⟩
  exact ⟨r,M.order.mpr (ok.mono fun _ h => h.1),cone_mono (M.order.mpr (ok.mono fun _ h => h.2))⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
