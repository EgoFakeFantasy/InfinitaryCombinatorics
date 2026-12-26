import Formalizations.CHBracket.Chain
import Formalizations.CHBracket.RowEvents

/-!
# Boolean events on represented preorders

Only a preorder presentation by families modulo the ultrafilter is
required. The map on Boolean values is exact on cones and commutes
with all meets and joins shorter than κ.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} {M : MeasureAt κ} {Q R : Type} [Preorder Q] [Preorder R]

structure Presentation (M : MeasureAt κ) (Q R : Type) [Preorder Q] [Preorder R] where
  row : Q → Stage κ → R
  order : ∀ {p q}, p ≤ q ↔ ∀ᶠ i in M.U, row p i ≤ row q i
  onto : ∀ f, ∃ p, row p =ᶠ[M.U] f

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

theorem refines {p : Q} {v : Stage κ → Completion R} (h : (p,v) ∉ T.table) :
    ∃ q ≤ p, (q,vᶜ) ∈ T.table := by
  have fail := (M.dichotomy (fun i => cone (T.row p i) ≤ v i)).resolve_left h
  have ex (i) : ∃ r ≤ T.row p i, ¬ cone (T.row p i) ≤ v i → cone r ≤ (v i)ᶜ := by
    by_cases l : cone (T.row p i) ≤ v i
    · exact ⟨_,le_rfl,fun e => (e l).elim⟩
    obtain ⟨q,u,e⟩ := below_compl l
    exact ⟨q,u,fun _ => e⟩
  choose f hf proof using ex
  obtain ⟨q,hq⟩ := T.onto f
  exact ⟨q,T.order.mpr (hq.mono fun i e => e.le.trans (hf _)),
    (hq.and fail).mono fun i h => (cone_mono h.1.le).trans (proof i h.2)⟩

def lift : BoundedLatticeHom (Stage κ → Completion R) (Completion Q) :=
  T.valid.extension.choose

theorem read (p : Q) (v : Stage κ → Completion R) :
    cone p ≤ T.lift v ↔ ∀ᶠ i in M.U, cone (T.row p i) ≤ v i := by
  have step : ∀ q w, (q,w) ∈ T.table → cone q ≤ T.lift w := T.valid.extension.choose_spec
  refine ⟨fun h => ?_,step _ _⟩
  by_contra bad
  obtain ⟨q,l,u⟩ := T.refines (p := p) (v := v) bad
  have both := le_inf ((cone_mono l).trans h) (step q _ u)
  rw [map_compl',inf_compl_eq_bot] at both
  exact cone_pos _ (bot_unique both)

theorem respects {a b : Stage κ → Completion R} (l : ∀ᶠ i in M.U, a i ≤ b i) :
    T.lift a ≤ T.lift b :=
  order_on_cones fun _ h => (T.read _ _).mpr
    (((T.read _ _).mp h).and l |>.mono fun _ e => e.1.trans e.2)

theorem congr {a b : Stage κ → Completion R} (l : a =ᶠ[M.U] b) : T.lift a = T.lift b :=
  le_antisymm (T.respects (l.mono fun _ h => h.le)) (T.respects (l.mono fun _ h => h.ge))

theorem meet {I : Type} (small : #I < κ) (v : I → Stage κ → Completion R) :
    T.lift (fun i => ⨅ j, v j i) = ⨅ j, T.lift (v j) := by
  refine le_antisymm (le_iInf fun j => T.respects (Eventually.of_forall fun _ => iInf_le _ j))
    (order_on_cones fun p h => (T.read _ _).mpr ?_)
  exact (M.meet small (P := fun j i => cone (T.row p i) ≤ v j i) fun j =>
    (T.read _ _).mp (h.trans (iInf_le _ j))).mono fun _ e => le_iInf e

theorem join {I : Type} (small : #I < κ) (v : I → Stage κ → Completion R) :
    T.lift (fun i => ⨆ j, v j i) = ⨆ j, T.lift (v j) := by
  apply compl_injective
  rw [← map_compl',compl_iSup]
  have eq : (fun i => ⨆ j, v j i)ᶜ = fun i => ⨅ j, (v j)ᶜ i :=
    funext fun _ => compl_iSup
  rw [eq,T.meet small (fun j => (v j)ᶜ)]
  simp only [map_compl']

theorem cone_of (p : Q) : T.lift (fun i => cone (T.row p i)) = cone p := by
  refine le_antisymm (order_on_cones fun q h => cone_le_of_dense fun t l => ?_)
    ((T.read _ _).mpr (Eventually.of_forall fun _ => le_rfl))
  have compat : ∀ᶠ i in M.U, Compatible (T.row t i) (T.row p i) :=
    ((T.read _ _).mp ((cone_mono l).trans h)).mono fun i e => cone_compat.mp (by
      rw [inf_eq_left.mpr e]; exact cone_pos _)
  have ex (i) : ∃ r, Compatible (T.row t i) (T.row p i) →
      r ≤ T.row t i ∧ r ≤ T.row p i := by
    by_cases b : Compatible (T.row t i) (T.row p i)
    · obtain ⟨r,e⟩ := b
      exact ⟨r,fun _ => e⟩
    exact ⟨T.row t i,fun e => (b e).elim⟩
  choose f hf using ex
  obtain ⟨r,u⟩ := T.onto f
  have ok : ∀ᶠ i in M.U, T.row r i ≤ T.row t i ∧ T.row r i ≤ T.row p i :=
    (u.and compat).mono fun i h =>
      ⟨h.1.le.trans (hf i h.2).1,h.1.le.trans (hf i h.2).2⟩
  exact ⟨r,T.order.mpr (ok.mono fun _ h => h.1),cone_mono (T.order.mpr (ok.mono fun _ h => h.2))⟩

end Presentation

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
