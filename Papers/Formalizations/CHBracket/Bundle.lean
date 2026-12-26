import Formalizations.CHBracket.Neighborhood

/-!
# A common prefix followed by a continuous family of tails

Every prefix address has an actual tail condition. Strengthening
the prefix changes the argument of the tail family by the unique
address map of that strengthening.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

structure Family (D : Λ → Type) [∀ i, Inhabited (D i)]
    (E : Γ → Type) [∀ i, Inhabited (E i)] (s : WithTop Γ) where
  base : Full D
  tail : A Λ → Plan E s
  supp : ∀ x y, (tail x).supp = (tail y).supp
  dom : ∀ x y, (tail x).dom = (tail y).dom
  cont : Continuous (fun z : A Λ × A Γ => (tail z.1).f z.2)
  flat : ∀ i ν, Flat (fun z : A Λ × A Γ => (tail z.1).pay i ν z.2)

namespace Family
open Plan

variable {p q : Family D E s} {a b : Full D}

def pair (a : Full D) (w : Plan E s) : Family D E s where
  base := a
  tail _ := w
  supp _ _ := rfl
  dom _ _ := rfl
  cont := w.chart.cont.comp continuous_snd
  flat i ν := (w.flat i ν).comp continuous_snd

structure Ext (q p : Family D E s) : Prop where
  base : q.base ≤ p.base
  tail : ∀ x, q.tail x ≤ p.tail (pull base x)

instance : Preorder (Family D E s) where
  le := Ext
  le_refl _ := ⟨le_rfl,fun _ => by rw [pull_id]⟩
  le_trans _ _ _ u v := ⟨u.base.trans v.base,fun x => by
    rw [pull_comp u.base v.base]
    exact (u.tail x).trans (v.tail _)⟩

instance : OrderTop (Family D E s) where
  top := pair ⊤ ⊤
  le_top p := ⟨show p.base ≤ (⊤ : Full D) from le_top,fun _ => le_top⟩

instance : Inhabited (Family D E s) := ⟨⊤⟩

theorem base_mono (l : q ≤ p) : q.base ≤ p.base := Ext.base l

theorem tail_mono (l : q ≤ p) (x : A Λ) : q.tail x ≤ p.tail (pull (base_mono l) x) :=
  Ext.tail l x

def rebase (p : Family D E s) (l : a ≤ p.base) : Family D E s where
  base := a
  tail := p.tail ∘ pull l
  supp _ _ := p.supp _ _
  dom _ _ := p.dom _ _
  cont := p.cont.comp (((tri_pull l).cont.comp continuous_fst).prodMk continuous_snd)
  flat i ν := (p.flat i ν).comp (((tri_pull l).cont.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem rebase_base (l : a ≤ p.base) : (p.rebase l).base = a := rfl
@[simp] theorem rebase_tail (l : a ≤ p.base) (x) :
    (p.rebase l).tail x = p.tail (pull l x) := rfl

theorem rebase_le (l : a ≤ p.base) : p.rebase l ≤ p := ⟨l,fun _ => le_rfl⟩

theorem le_rebase (l : a ≤ p.base) (u : q ≤ p) (h : q.base ≤ a) : q ≤ p.rebase l :=
  ⟨h,fun x => by
    have k := tail_mono u x
    rw [pull_comp h l] at k
    exact k⟩

theorem rebase_mono (u : q ≤ p) (l : a ≤ q.base) (m : b ≤ p.base) (e : a ≤ b) :
    q.rebase l ≤ p.rebase m := le_rebase m ((rebase_le l).trans u) e

theorem below_pair : q ≤ pair a (⊤ : Plan E s) ↔ q.base ≤ a :=
  ⟨base_mono,fun h => ⟨h,fun _ => le_top⟩⟩

theorem projection (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] (s : WithTop Γ) :
    IsProjection (fun p : Family D E s => p.base) where
  mono _ _ l := base_mono l
  dense q := ⟨pair q ⊤,le_rfl⟩
  lift p _ l := ⟨p.rebase l,rebase_le l,le_rfl⟩

def cut (p : Family D E s) (t : WithTop Γ) : Family D E t where
  base := p.base
  tail x := (p.tail x).cut t
  supp x y := by simp only [Plan.cut,p.supp x y]
  dom x y := by simp only [Plan.cut,p.dom x y]
  cont := trim_cont p.cont continuous_snd
  flat i ν := by
    by_cases h : (i : WithTop Γ) < t
    · simp only [Plan.cut,ite_eq_left h]
      exact p.flat _ _
    simp only [Plan.cut,ite_eq_right h]
    exact flat_const _

@[simp] theorem cut_base (p : Family D E s) (t) : (p.cut t).base = p.base := rfl
@[simp] theorem cut_tail (p : Family D E s) (t) (x) : (p.cut t).tail x = (p.tail x).cut t := rfl

theorem ext {p q : Family D E s} (h : p.base = q.base) (e : p.tail = q.tail) : p = q := by
  cases p; cases q; cases h; cases e; rfl

@[simp] theorem cut_self (p : Family D E s) : p.cut s = p :=
  ext rfl (funext fun _ => Plan.cut_self _)

@[simp] theorem cut_cut (p : Family D E s) (l : t ≤ u) : (p.cut u).cut t = p.cut t :=
  ext rfl (funext fun _ => Plan.cut_cut _ l)

theorem cut_mono (l : q ≤ p) (t : WithTop Γ) : q.cut t ≤ p.cut t :=
  ⟨show q.base ≤ p.base from base_mono l,fun x => Plan.cut_mono (tail_mono l x) _⟩

theorem cut_rebase (l : a ≤ p.base) (t : WithTop Γ) :
    (p.rebase l).cut t = (p.cut t).rebase l := rfl

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
