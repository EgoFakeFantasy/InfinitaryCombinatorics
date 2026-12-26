import Formalizations.CHBracket.RowEvents

/-!
# Transfer of one entire finite tree of restrictions

The front lives over the second system alone. We attach a fixed
first condition and translate its leaves to row events. Induction on
a realized row tree projects away the first coordinate, retaining a
single large set of indices for **all** the leaves. This proof takes
place entirely in the original Boolean algebras.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section
variable {V P I D : Type} [Preorder P] [LinearOrder I] {S : System.{0} I} {i j : I}

/-- All leaves are at the same final cut j. The rooted tree remembers
the labels of the leaves and the exact restriction of each child. -/
inductive Shape (S : System.{0} I) (j : I) (D : Type) : ∀ i, S.P i → Type where
  | leaf (q : S.P j) (a : D) : Shape S j D j q
  | split {i k : I} {q : S.P i} (l : i ≤ k) {n : ℕ}
      (p : Fin (n+1) → S.P k) (eq : ∀ a, S.cut l (p a) = q)
      (sub : ∀ a, Shape S j D k (p a)) : Shape S j D i q

namespace Shape

def Leaves (R : D → S.P j → Prop) : {i : I} → {q : S.P i} → Shape S j D i q → Prop
  | _, _, .leaf q a => R a q
  | _, _, .split _ _ _ sub => ∀ a, (sub a).Leaves R

def Realizes (R : D → S.P j → Prop) :
    {i : I} → {q : S.P i} → Shape S j D i q → S.P i → Prop
  | _, _, .leaf q a, t => t ≤ q ∧ R a t
  | _, q, .split l _ _ sub, t =>
    t ≤ q ∧ ∀ a, ∃ r, S.cut l r = t ∧ (sub a).Realizes R r

theorem Leaves.mono {q : S.P i} {F : Shape S j D i q} {R R' : D → S.P j → Prop}
    (h : F.Leaves R) (le : ∀ a t, R a t → R' a t) : F.Leaves R' := by
  induction F with
  | leaf q a => exact le a q h
  | split _ _ _ _ ih => exact fun a => ih a (h a)

variable (h : Measure V P) (ex : S.Exact) (onto : S.Onto)

def expand (r : P) (b : D → V → S.BA j) :
    {i : I} → {q : S.P i} → Shape S j D i q →
      (S.rowMarks h ex onto).Front i (r,q)
  | _, _, .leaf q a => Marks.Front.leaf (M := S.rowMarks h ex onto)
      (i := j) (r,q) (Row.eventMap h (S.P j) (b a))
  | _, _, .split l p eq sub =>
    Marks.Front.split (M := S.rowMarks h ex onto) l (fun a => (r,p a)) (fun a => Prod.ext rfl (eq a))
      (fun a => (sub a).expand r b)

def readMap (T : (S.rowMarks h ex onto).Tower) (j : I) :
    BoundedLatticeHom (V → S.BA j) (Completion (P × S.P j)) :=
  (T.π j).comp (Row.eventMap h (S.P j))

theorem ready (T : (S.rowMarks h ex onto).Tower) {q : S.P i}
    (F : Shape S j D i q) (r : P) (b : D → V → S.BA j)
    (l : F.Leaves fun a t => cone (r,t) ≤ readMap h ex onto T j (b a)) :
    Marks.Front.Ready T (F.expand h ex onto r b) := by
  induction F with
  | leaf => exact l
  | split _ _ _ _ ih =>
    exact fun a => ih a (l a)

theorem pointwise {q : S.P i} (F : Shape S j D i q) (r : P) (b : D → V → S.BA j)
    (u : Row h (S.P i)) (ok : (F.expand h ex onto r b).Realizes u) :
    Holds h u.first (fun x => F.Realizes (fun a t => cone t ≤ b a x) (u.vals x)) := by
  induction F with
  | leaf q a =>
    exact Holds.and ok.1.2 ((Row.event_iff h _ u (b a)).mp ok.2)
  | @split i k q l n p eq sub ih =>
    choose v ev good using ok.2
    have common (a) : Holds h u.first (fun x =>
        ∃ t, S.cut l t = u.vals x ∧ (sub a).Realizes (fun c z => cone z ≤ b c x) t) := by
      have e : S.restrictRow h l (v a) = u := ev a
      have aux := ih a (v a) (good a)
      rw [← e]
      exact aux.mono fun x hx => ⟨(v a).vals x,rfl,hx⟩
    exact Holds.and ok.1.2 (Holds.finite common)

variable {h ex onto}

/-- The transfer in quotient form. The same index satisfies all
terminal restrictions of the realized tree. -/
theorem transfer (T : (S.rowMarks h ex onto).Tower)
    [Subsingleton (S.P i)] [Nonempty (S.P i)] {q : S.P i}
    (F : Shape S j D i q) (r : P) (b : D → V → S.BA j)
    (l : F.Leaves fun a t => cone (r,t) ≤ readMap h ex onto T j (b a)) :
    Holds h r (fun x => ∃ y, F.Realizes (fun a t => cone t ≤ b a x) y) := by
  apply cone_le_of_dense
  intro w le
  let m : Row h (S.P i) := Row.const h (w,q)
  have sub : m ≤ (S.rowMarks h ex onto).mark ((S.product P).cut le_rfl (r,q)) := by
    change m ≤ Row.const h (r,S.cut (le_refl i) q)
    rw [S.refl]
    exact Row.const_mono h (show (w,q) ≤ (r,q) from ⟨le,le_rfl⟩)
  obtain ⟨s,ls,ok⟩ := (F.expand h ex onto r b).simultaneous T
    (S.rowMarks_base h ex onto) (S.rows_exact h ex onto) le_rfl
    (F.ready h ex onto T r b l) m sub
  have ls' : (s : Row h (S.P i)).first ≤ w := ls.1
  exact ⟨s.first,ls',(F.pointwise h ex onto r b s ok).mono fun _ e => ⟨_,e⟩⟩

end Shape
end
end InfinitaryCombinatorics.Formalizations.CHBracket
