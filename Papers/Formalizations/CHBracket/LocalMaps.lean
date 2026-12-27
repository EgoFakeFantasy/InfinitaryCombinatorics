import Formalizations.CHBracket.Fine

/-!
# Closing a hull under specified operations on small types

The coding is fixed before choosing a hull. These lemmas close a
collection of rows or tables under an individual map, with no
requirement to close it under all maps of the same type at once.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} {A B C D E I : Type}

namespace Hull
variable (M : Hull κ)

def Allows (g : A → B) :=
  ∀ {v : Stage κ → A}, M.Good v → M.Good (fun i => g (v i))

def Allows₂ (g : A → B → C) :=
  ∀ {v : Stage κ → A} {w : Stage κ → B},
    M.Good v → M.Good w → M.Good (fun i => g (v i) (w i))

def Allows₃ (g : A → B → C → D) :=
  ∀ {v : Stage κ → A} {w : Stage κ → B} {u : Stage κ → C},
    M.Good v → M.Good w → M.Good u → M.Good (fun i => g (v i) (w i) (u i))

def Collects (g : (I → A) → B) :=
  ∀ v : I → Stage κ → A, (∀ n, M.Good (v n)) → M.Good (fun i => g (fun n => v n i))

variable {M}

theorem Allows.grid {g : A → B} (l : M.Allows g) {v : Stage κ → Stage κ → A} (p : M.Grid v) :
    M.Grid (fun i j => g (v i j)) := l p

theorem Allows₂.grid {g : A → B → C} (l : M.Allows₂ g)
    {v : Stage κ → Stage κ → A} {w : Stage κ → Stage κ → B} (p : M.Grid v) (q : M.Grid w) :
    M.Grid (fun i j => g (v i j) (w i j)) := l p q

theorem Allows₃.grid {g : A → B → C → D} (l : M.Allows₃ g)
    {v : Stage κ → Stage κ → A} {w : Stage κ → Stage κ → B} {u : Stage κ → Stage κ → C}
    (p : M.Grid v) (q : M.Grid w) (r : M.Grid u) :
    M.Grid (fun i j => g (v i j) (w i j) (u i j)) := l p q r

end Hull
variable (h : κ.IsInaccessible)

include h in
theorem size_pair (a : #A ≤ κ) (b : #B ≤ κ) : #(A × B) ≤ κ := by
  simpa only [mk_prod,lift_id] using (mul_le_mul' a b).trans_eq (mul_eq_self h.aleph0_lt.le)

theorem fine_map (a : #A ≤ κ) (g : A → B) : ∀ᶠ M in fine h, M.Allows g := by
  let f := number h (Y := A)
  let r := fun x => number h (g x)
  let d := Function.extend f r id
  filter_upwards [fine_member h d] with M e
  intro v m
  have t := M.compose e (show (fun i => f (v i)) ∈ M.S from m)
  simpa only [Hull.Good,d,(number_inj h a).extend_apply,f,r] using t

theorem fine_pair (a : #A ≤ κ) (b : #B ≤ κ) :
    ∀ᶠ M in fine h, M.Allows₂ (@Prod.mk A B) := by
  let f (p : A × B) := indices h (number h p.1,number h p.2)
  have inj : Function.Injective f := by
    intro x y e
    have eq := Prod.mk.inj ((indices h).injective e)
    exact Prod.ext (number_inj h a eq.1) (number_inj h b eq.2)
  let d := Function.extend f (number h) id
  filter_upwards [fine_member h d] with M e
  intro v w l m
  have t := M.compose e (M.pair (f := fun i => number h (v i)) (g := fun i => number h (w i)) l m)
  change (fun i => d (f (v i,w i))) ∈ M.S at t
  simpa only [Hull.Good,d,inj.extend_apply] using t

theorem fine_map₂ (a : #A ≤ κ) (b : #B ≤ κ) (g : A → B → C) :
    ∀ᶠ M in fine h, M.Allows₂ g := by
  filter_upwards [fine_pair h a b,fine_map h (size_pair h a b) (Function.uncurry g)] with M x y
  exact fun p q => y (x p q)

theorem fine_map₃ (a : #A ≤ κ) (b : #B ≤ κ) (c : #C ≤ κ) (g : A → B → C → D) :
    ∀ᶠ M in fine h, M.Allows₃ g := by
  filter_upwards [fine_pair h a b,fine_map₂ h (size_pair h a b) c (Function.uncurry g)] with M x y
  exact fun p q r => y (x p q) r

theorem fine_collect [Countable I] (a : #A ≤ κ) (g : (I → A) → B) :
    ∀ᶠ M in fine h, M.Collects g := by
  obtain ⟨⟨t,ti⟩⟩ := (inferInstance : Countable I)
  let z := (mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne h.ne_zero)).some
  let f (v : I → A) : ℕ → Stage κ := Function.extend t (fun n => number h (v n)) (fun _ => z)
  have inj : Function.Injective f := by
    intro v w e
    funext n
    have k := congrFun e (t n)
    exact number_inj h a (by simpa only [f,ti.extend_apply] using k)
  let d := Function.extend f (fun x => number h (g x)) (fun _ => z)
  filter_upwards [fine_operation h d] with M ok
  intro v m
  have mem (n : ℕ) : (fun i => f (fun j => v j i) n) ∈ M.S := by
    by_cases u : ∃ j, t j = n
    · obtain ⟨j,rfl⟩ := u
      simpa only [f,ti.extend_apply,Hull.Good] using m j
    simpa only [f,Function.extend_apply' _ _ _ u] using M.const_mem z
  have k := ok (fun n i => f (fun j => v j i) n) mem
  simpa only [Hull.Good,d,inj.extend_apply] using k

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
