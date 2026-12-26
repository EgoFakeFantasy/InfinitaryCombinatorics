import Formalizations.CHBracket.Cube

/-!
# Countable supports with continuous names for the collapses

At each coordinate i the Sacks output is followed by a partial
function on ω₁ with values in D i. Its domain is fixed on a condition.
The values at a slot can depend on all Sacks addresses through i.
Unused slots have a canonical value, with no ordering constraint on it.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

def Flat {B Y : Type} [TopologicalSpace B] (f : B → Y) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem Flat.comp {B Y T : Type} [TopologicalSpace B] [TopologicalSpace T]
    {f : B → Y} {g : T → B} (hf : Flat f) (hg : Continuous g) : Flat (f ∘ g) :=
  fun x => (hg.tendsto x).eventually (hf _)

theorem flat_const {B Y : Type} [TopologicalSpace B] (y : Y) : Flat (fun _ : B => y) :=
  fun _ => Eventually.of_forall fun _ => rfl

/-- The value of s is the first omitted coordinate. -/
@[ext]
structure Plan (D : Λ → Type) [∀ i, Inhabited (D i)] (s : WithTop Λ) where
  supp : Set Λ
  small : supp.Countable
  bounded : ∀ i ∈ supp, (i : WithTop Λ) < s
  f : A Λ → A Λ
  chart : ChartMap f
  fixed : ∀ i ∉ supp, ∀ x, f x i = x i
  dom : Set (Λ × OmegaOne)
  count : dom.Countable
  active : ∀ a ∈ dom, a.1 ∈ supp
  pay : ∀ i, OmegaOne → A Λ → D i
  unused : ∀ i ν, (i,ν) ∉ dom → ∀ x, pay i ν x = default
  early : ∀ i ν x y, Same i x y → pay i ν x = pay i ν y
  flat : ∀ i ν, Flat (pay i ν)

namespace Plan

def free (D : Λ → Type) [∀ i, Inhabited (D i)] (s : WithTop Λ) : Plan D s where
  supp := ∅
  small := countable_empty
  bounded _ e := e.elim
  f := id
  chart := .identity
  fixed _ _ _ := rfl
  dom := ∅
  count := countable_empty
  active _ e := e.elim
  pay _ _ _ := default
  unused _ _ _ _ := rfl
  early _ _ _ _ _ := rfl
  flat _ _ := flat_const _

instance : Inhabited (Plan D s) := ⟨free D s⟩

/-- Extension permits reparameterization of the surviving branches. -/
structure Extends (q p : Plan D s) : Prop where
  supp : p.supp ⊆ q.supp
  dom : p.dom ⊆ q.dom
  branch : ∀ x, ∃ y, p.f y = q.f x ∧
    ∀ i ν, (i,ν) ∈ p.dom → p.pay i ν y = q.pay i ν x

instance : Preorder (Plan D s) where
  le := Extends
  le_refl p := ⟨Subset.rfl,Subset.rfl,fun x => ⟨x,rfl,fun _ _ _ => rfl⟩⟩
  le_trans _ _ _ u v := by
    refine ⟨v.supp.trans u.supp,v.dom.trans u.dom,fun x => ?_⟩
    obtain ⟨y,e,hy⟩ := u.branch x
    obtain ⟨z,l,hz⟩ := v.branch y
    exact ⟨z,l.trans e,fun i ν h => (hz i ν h).trans (hy i ν (v.dom h))⟩

instance : OrderTop (Plan D s) where
  top := free D s
  le_top _ := ⟨empty_subset _,empty_subset _,fun _ => ⟨_,rfl,fun _ _ h => h.elim⟩⟩

variable {p q r : Plan D s}

def pull (h : q ≤ p) (x : A Λ) : A Λ := (Extends.branch h x).choose

@[simp] theorem apply_pull (h : q ≤ p) (x : A Λ) : p.f (pull h x) = q.f x :=
  (Extends.branch h x).choose_spec.1

theorem pay_pull (h : q ≤ p) (x : A Λ) (i : Λ) (ν : OmegaOne) (l : (i,ν) ∈ p.dom) :
    p.pay i ν (pull h x) = q.pay i ν x := (Extends.branch h x).choose_spec.2 i ν l

theorem tri_pull (h : q ≤ p) : Tri (pull h) :=
  p.chart.toTri.factor q.chart.toTri (apply_pull h)

@[simp] theorem pull_id (h : p ≤ p) (x : A Λ) : pull h x = x :=
  p.chart.inj (apply_pull h _)

theorem pull_comp (u : r ≤ q) (v : q ≤ p) (x : A Λ) :
    pull (u.trans v) x = pull v (pull u x) := by
  apply p.chart.inj
  rw [apply_pull,apply_pull,apply_pull]

theorem pull_fixed (h : q ≤ p) {i : Λ} (hi : i ∉ q.supp) (x : A Λ) :
    pull h x i = x i := by
  rw [← p.fixed i (fun e => hi (Extends.supp h e)) (pull h x),apply_pull,q.fixed i hi]

/-- Strengthen all the coordinates by one triangular chart. -/
def refine (p : Plan D s) {U : Set Λ} (small : U.Countable)
    (bd : ∀ i ∈ U, (i : WithTop Λ) < s) {g : A Λ → A Λ} (chart : ChartMap g)
    (fix : ∀ i ∉ U, ∀ x, g x i = x i) : Plan D s where
  supp := p.supp ∪ U
  small := p.small.union small
  bounded i h := h.elim (p.bounded i) (bd i)
  f := p.f ∘ g
  chart := p.chart.comp chart
  fixed i h x := (p.fixed i (fun l => h (.inl l)) _).trans (fix i (fun l => h (.inr l)) x)
  dom := p.dom
  count := p.count
  active a h := .inl (p.active a h)
  pay i ν := p.pay i ν ∘ g
  unused i ν l _ := p.unused i ν l _
  early i ν _ _ e := p.early i ν _ _ (chart.atCut.mpr e)
  flat i ν := (p.flat i ν).comp chart.cont

theorem refine_le (p : Plan D s) {U : Set Λ} (small : U.Countable)
    (bd : ∀ i ∈ U, (i : WithTop Λ) < s) {g : A Λ → A Λ} (chart : ChartMap g)
    (fix : ∀ i ∉ U, ∀ x, g x i = x i) : p.refine small bd chart fix ≤ p :=
  ⟨subset_union_left,Subset.rfl,fun x => ⟨g x,rfl,fun _ _ _ => rfl⟩⟩

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
