import Formalizations.CHBracket.LocalMaps

/-!
# Quantifying over an encoded ground type

A single enumeration suffices. We use the selector on a Boolean
table to obtain a row of witnesses. Substitution then gives closure
under quantification, and uniqueness gives closure under implicitly
defined functions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} {Y : Type}

namespace Hull

structure Enumerates (M : Hull κ) (Y : Type) : Prop where
  onto : ∃ f : Stage κ → Y, M.Good f ∧ Function.Surjective f

theorem enumerates (h : κ.IsInaccessible) [Nonempty Y] (s : #Y ≤ κ) :
    ∀ᶠ M in fine h, M.Enumerates Y := by
  obtain ⟨e⟩ := s.trans_eq (mk_ord_toType κ).symm
  filter_upwards [fine_good h (Function.invFun e)] with M g
  exact ⟨_,g,(Function.leftInverse_invFun e.injective).surjective⟩

variable (M : Hull κ)

def Local (P : Stage κ → Y → Prop) :=
  ∀ {f : Stage κ → Stage κ} {g : Stage κ → Y}, f ∈ M.S → M.Good g →
    M.Good fun i => P (f i) (g i)

variable {M} {P : Stage κ → Y → Prop}

theorem Local.select (ok : M.Local P) (e : M.Enumerates Y) :
    ∃ g, M.Good g ∧ ∀ i, (∃ y, P i y) → P i (g i) := by
  obtain ⟨u,good,sur⟩ := e.onto
  have t : M.Grid (fun i j => P i (u j)) := ok M.left (good.subst M.right)
  obtain ⟨f,hf,w⟩ := M.chooseRow _ t
  refine ⟨_,good.subst hf,fun i h => w i ?_⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨j,rfl⟩ := sur y
  exact ⟨j,hy⟩

theorem Local.exists_good (ok : M.Local P) (e : M.Enumerates Y) :
    M.Good (fun i => ∃ y, P i y) := by
  obtain ⟨g,m,u⟩ := ok.select e
  have eq : (fun i => ∃ y, P i y) = fun i => P i (g i) :=
    funext fun i => propext ⟨u i,fun h => ⟨_,h⟩⟩
  rw [eq]
  exact ok M.ident m

theorem Local.unique (ok : M.Local P) (e : M.Enumerates Y) {f : Stage κ → Y}
    (h : ∀ i y, P i y ↔ f i = y) : M.Good f := by
  obtain ⟨g,m,u⟩ := ok.select e
  have eq : f = g := funext fun i => (h _ _).mp (u _ ⟨_,(h i _).mpr rfl⟩)
  rwa [eq]

theorem Grid.diagonal {v : Stage κ → Stage κ → Y} (ok : M.Grid v)
    {u : Stage κ → Stage κ} (h : u ∈ M.S) : M.Grid (fun i j => v (u i) j) :=
  ok.eval (M.compose h M.left) M.right

theorem Grid.constants {v : Stage κ → Stage κ → Y} (ok : M.Grid v)
    (e : M.Enumerates Y) (eq : M.Allows₂ (fun a b : Y => a = b))
    (f : Stage κ → Y) (l : ∀ i, v i =ᶠ[M.U] fun _ => f i) : M.Good f := by
  let P (i) (a : Y) := ∀ᶠ j in M.U, v i j = a
  have h : M.Local P := by
    intro u g m d
    exact (eq.grid (ok.diagonal m) d.firstCol).limit
  apply h.unique e
  intro i y
  constructor
  · intro k
    obtain ⟨_,a,b⟩ := ((l i).and k).exists
    exact a.symm.trans b
  rintro rfl
  exact l i

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
