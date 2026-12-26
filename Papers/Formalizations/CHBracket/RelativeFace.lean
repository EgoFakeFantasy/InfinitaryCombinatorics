import Formalizations.CHBracket.Synchronized
import Formalizations.CHBracket.Join

/-!
# Faces and pure refinements relative to a common prefix

The protected coordinates belong to the tail. There is no restriction
on how much the ground prefix may be strengthened.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

def part (p : Family D E ⊤) (S : Finset Γ) (w : Γ → Word n) : Family D E ⊤ where
  base := p.base
  tail x := (p.tail x).part S w
  supp x y := congrArg (· ∪ (↑S : Set Γ)) (p.supp x y)
  dom := p.dom
  cont := p.cont.comp (continuous_fst.prodMk ((tag_chart S w).cont.comp continuous_snd))
  flat i ν := (p.flat i ν).comp (continuous_fst.prodMk ((tag_chart S w).cont.comp continuous_snd))

@[simp] theorem part_base (p : Family D E ⊤) (S : Finset Γ) (w : Γ → Word n) :
    (p.part S w).base = p.base := rfl

@[simp] theorem part_tail (p : Family D E ⊤) (S : Finset Γ) (w : Γ → Word n) (x) :
    (p.part S w).tail x = (p.tail x).part S w := rfl

theorem le_same (eq : q.base = p.base) : q ≤ p ↔ ∀ x, q.tail x ≤ p.tail x := by
  have u (x) : pull eq.le x = x := p.base.chart.inj ((apply_pull eq.le _).trans
    (congrArg (fun z : Full D => z.f x) eq))
  exact ⟨fun h x => (tail_mono h x).trans_eq (congrArg p.tail (u x)),fun h =>
    ⟨eq.le,fun x => by rw [u]; exact h x⟩⟩

theorem part_le (p : Family D E ⊤) (S : Finset Γ) (w : Γ → Word n) : p.part S w ≤ p :=
  (le_same (p := p) (q := p.part S w) rfl).mpr fun x => Plan.part_le (p.tail x) S w

theorem part_congr (h : ∀ i ∈ S, w i = v i) : p.part S w = p.part S v :=
  Family.ext rfl (funext fun _ => Plan.part_congr h)

theorem part_cut (p : Family D E ⊤) (k : Γ) (b : Word n) :
    (p.part {k} (fun _ => b)).cut k = p.cut k :=
  Family.ext rfl (funext fun _ => Plan.part_cut _ _ _)

theorem part_split (p : Family D E ⊤) (h : k ∉ S) (u : Γ → Word n) (b : Word n) :
    (p.part {k} (fun _ => b)).part S u = p.part (insert k S) (Function.update u k b) :=
  Family.ext rfl (funext fun _ => Plan.part_split _ h _ _)

theorem part_self (p : Family D E ⊤) (u : Γ → Word n) : p.part ∅ u = p :=
  Family.ext rfl (funext fun _ => Plan.part_self _ _)

def Pure (g : Guard Γ) (p q : Family D E ⊤) : Prop :=
  ∃ l : q.base ≤ p.base, ∀ x, Plan.Pure g (p.tail (pull l x)) (q.tail x)

namespace Pure
theorem sub (h : Pure g p q) : q ≤ p := ⟨h.choose,fun x => (h.choose_spec x).sub⟩

theorem tail (h : Pure g p q) (x) : Plan.Pure g (p.tail (pull (base_mono h.sub) x)) (q.tail x) :=
  h.choose_spec _

theorem refl (p : Family D E ⊤) : Pure g p p :=
  ⟨le_rfl,fun _ => by rw [pull_id]; exact .refl _ _⟩

theorem trans (h : Pure g p q) (l : Pure g q r) : Pure g p r :=
  ⟨l.choose.trans h.choose,fun x => by
    rw [pull_comp l.choose h.choose]
    exact (h.tail _).trans (l.tail _)⟩

theorem reduce (h : Pure g p q) (l : S ⊆ g.1) (k : n ≤ g.2) :
    Pure (S,n) p q := ⟨h.choose,fun x => (h.tail x).reduce l k⟩

theorem keep (h : Pure (S,n) p q) (u : Γ → Word n) : q.part S u ≤ p.part S u :=
  ⟨h.choose,fun x => (h.tail x).keep u⟩

theorem rebase {a : Full D} (l : a ≤ p.base) : Pure g p (p.rebase l) :=
  ⟨l,fun _ => .refl _ _⟩

end Pure

theorem pure_empty (h : q ≤ p) (n : ℕ) : Pure (∅,n) p q :=
  ⟨base_mono h,fun x => ⟨tail_mono h x,fun _ _ k => (Finset.notMem_empty _ k).elim⟩⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
