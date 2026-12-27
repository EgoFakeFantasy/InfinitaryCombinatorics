import Formalizations.CHBracket.LocalLogic

/-!
# Families contained in a single table

A family may be indexed externally, but all its rows must come from
one table of the local collection. The filter can intersect a short
family of such predicates, even when the index map is external.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {A B C I J : Type} {M : Hull κ}
variable {v : I → Stage κ → A} {w : I → Stage κ → B}

def Listed (M : Hull κ) (v : I → Stage κ → A) : Prop :=
  ∃ (d : I → Stage κ) (F : Stage κ → Stage κ → A), M.Grid F ∧ ∀ i, F (d i) = v i

theorem Listed.subst (h : M.Listed v) (f : J → I) : M.Listed (fun i => v (f i)) := by
  obtain ⟨d,F,g,e⟩ := h
  exact ⟨d ∘ f,F,g,fun i => e (f i)⟩

theorem Listed.good (h : M.Listed v) (i : I) : M.Good (v i) := by
  obtain ⟨d,F,g,e⟩ := h
  rw [← e i]
  exact g.row _

theorem Grid.listed {v : Stage κ → Stage κ → A} (h : M.Grid v) : M.Listed v :=
  ⟨id,v,h,fun _ => rfl⟩

theorem Good.repeated {u : Stage κ → A} (h : M.Good u) : M.Listed (fun _ : I => u) := by
  obtain ⟨i,_⟩ := (Eventually.of_forall (f := M.U) (fun _ => trivial)).exists
  exact ⟨fun _ => i,_,h.secondCol,fun _ => rfl⟩

theorem Enumerates.constants (e : M.Enumerates A) (f : I → A) :
    M.Listed (fun i _ => f i) := by
  obtain ⟨a,ha,p⟩ := e.onto
  choose d hd using fun i => p (f i)
  exact ⟨d,_,ha.firstCol,fun i => funext fun _ => hd i⟩

theorem Listed.inter {p : I → Stage κ → Prop} (h : M.Listed p) (size : #I < κ)
    (many : ∀ i, ∀ᶠ j in M.U, p i j) : ∀ᶠ j in M.U, ∀ i, p i j := by
  obtain ⟨d,F,h,e⟩ := h
  simpa only [e] using M.rowMeet (p := F) h size d (by simpa only [e] using many)

theorem Listed.map {g : A → B} (h : M.Listed v) (a : M.Allows g) :
    M.Listed (fun i j => g (v i j)) := by
  obtain ⟨d,F,h,e⟩ := h
  exact ⟨d,_,a.grid h,fun i => by rw [e]⟩

theorem Listed.map₂ {g : A → B → C} (h : M.Listed v) (k : M.Listed w)
    (a : M.Allows₂ g) : M.Listed (fun i j => g (v i j) (w i j)) := by
  obtain ⟨d,F,h,e⟩ := h
  obtain ⟨l,G,k,t⟩ := k
  refine ⟨fun i => indices M.inaccessible (d i,l i),_,
    a.grid (h.diagonal M.left) (k.diagonal M.right),?_⟩
  intro i
  simp only [Equiv.symm_apply_apply,e,t]

/-- A change of representative is permitted before a pointwise
ultrapower construction. It is not permitted inside `Listed.inter`. -/
def Represented (M : Hull κ) (v : I → Stage κ → A) : Prop :=
  ∃ u, M.Listed u ∧ ∀ i, u i =ᶠ[M.U] v i

theorem Listed.rep (h : M.Listed v) : M.Represented v :=
  ⟨v,h,fun _ => EventuallyEq.rfl⟩

theorem Represented.subst (h : M.Represented v) (f : J → I) :
    M.Represented (fun i => v (f i)) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨_,hu.subst f,fun i => e (f i)⟩

theorem Represented.congr {u : I → Stage κ → A} (h : M.Represented v)
    (e : ∀ i, v i =ᶠ[M.U] u i) : M.Represented u := by
  obtain ⟨w,hw,t⟩ := h
  exact ⟨w,hw,fun i => (t i).trans (e i)⟩

theorem Represented.map {g : A → B} (h : M.Represented v) (a : M.Allows g) :
    M.Represented (fun i j => g (v i j)) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨_,hu.map a,fun i => (e i).mono fun _ t => congrArg g t⟩

theorem Represented.map₂ {g : A → B → C} (h : M.Represented v) (k : M.Represented w)
    (a : M.Allows₂ g) : M.Represented (fun i j => g (v i j) (w i j)) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨t,ht,s⟩ := k
  exact ⟨_,hu.map₂ ht a,fun i => ((e i).and (s i)).mono fun _ p => congrArg₂ g p.1 p.2⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
