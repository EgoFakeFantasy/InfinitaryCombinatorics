import Formalizations.CHBracket.BundleCut
import Formalizations.CHBracket.Front

/-!
# Synchronized products over the ground forcing

The two tail conditions must have exactly the same ground prefix.
Only the second tail gets restricted at the cuts of the system.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

@[ext]
structure Sync (D : Λ → Type) [∀ i, Inhabited (D i)]
    (E : Γ → Type) [∀ i, Inhabited (E i)] (s : WithTop Γ) where
  left : Family D E ⊤
  right : Family D E s
  same : left.base = right.base

namespace Family

def system (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] : System.{0} (WithTop Γ) where
  P := Family D E
  ord _ := inferInstance
  cut {_ _} _ p := p.cut _
  proj l := cut_projection D E l
  refl _ := cut_self _
  comp l _ _ := cut_cut _ l

theorem exactCut (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] : (system D E).Exact :=
  fun l _ _ h => ⟨splice h l,splice_le h l,cut_splice h l⟩

theorem initial [OrderBot Γ] (p : Family D E ⊥) : p = pair p.base ⊤ :=
  ext rfl (funext fun _ => Subsingleton.elim _ _)

theorem initial_le [OrderBot Γ] {p q : Family D E ⊥} : p ≤ q ↔ p.base ≤ q.base := by
  have e : q = pair q.base ⊤ := q.initial
  exact ⟨base_mono,fun h => (below_pair.mpr h).trans_eq e.symm⟩

end Family

namespace Sync

instance : Preorder (Sync D E s) := Preorder.lift (fun p => (p.left,p.right))

variable {p q : Sync D E s}

theorem left_le (l : q ≤ p) : q.left ≤ p.left := l.1
theorem right_le (l : q ≤ p) : q.right ≤ p.right := l.2

def cut (p : Sync D E s) (t : WithTop Γ) : Sync D E t :=
  ⟨p.left,p.right.cut t,p.same⟩

theorem cut_mono (l : q ≤ p) (t : WithTop Γ) : q.cut t ≤ p.cut t :=
  ⟨show q.left ≤ p.left from left_le l,Family.cut_mono (right_le l) _⟩

@[simp] theorem cut_self (p : Sync D E s) : p.cut s = p :=
  Sync.ext rfl (Family.cut_self _)

@[simp] theorem cut_cut (p : Sync D E s) (h : t ≤ u) : (p.cut u).cut t = p.cut t :=
  Sync.ext rfl (Family.cut_cut _ h)

theorem projection (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] (h : t ≤ s) :
    IsProjection (fun p : Sync D E s => p.cut t) where
  mono _ _ k := cut_mono k _
  dense q := ⟨q.cut s,((q.cut_cut h).trans q.cut_self).le⟩
  lift p q l := by
    let v := Family.splice (right_le l) h
    let w : Sync D E s := ⟨q.left,v,q.same⟩
    exact ⟨w,⟨left_le l,Family.splice_le (right_le l) h⟩,
      (show w.cut t = q from Sync.ext rfl (Family.cut_splice (right_le l) h)).le⟩

def system (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] : System.{0} (WithTop Γ) where
  P := Sync D E
  ord _ := inferInstance
  cut {_ _} _ p := p.cut _
  proj l := projection D E l
  refl _ := cut_self _
  comp l _ _ := cut_cut _ l

def initial (p : Family D E ⊤) [OrderBot Γ] : Sync D E ⊥ :=
  ⟨p,Family.pair p.base ⊤,rfl⟩

theorem initial_le [OrderBot Γ] {p q : Sync D E ⊥} : p ≤ q ↔ p.left ≤ q.left := by
  refine ⟨left_le,fun h => ⟨h,Family.initial_le.mpr ?_⟩⟩
  rw [← p.same,← q.same]
  exact Family.base_mono h

end Sync

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
