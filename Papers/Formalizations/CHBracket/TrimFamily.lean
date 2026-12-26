import Formalizations.CHBracket.Parametric

/-!
# Changing the tail parameterization continuously over the base

The new support is the union with one fixed countable set. All
payments are pulled back along the same address map as the outputs.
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

theorem lift_same (l : q ≤ p) (e : q.base = p.base) (x y z)
    (out : (p.tail x).f z = (q.tail x).f y) : liftAddr l x y = z := by
  have eq : pull (base_mono l) x = x :=
    p.base.chart.inj (by rw [apply_pull,e])
  apply (p.tail x).chart.inj
  exact (show (p.tail x).f (liftAddr l x y) = (q.tail x).f y from
    (congrArg (fun v => (p.tail v).f (liftAddr l x y)) eq.symm).trans
      (apply_pull (tail_mono l x) y)).trans out.symm

theorem trim (p : Family D E ⊤) {U : Set Γ} (small : U.Countable)
    {f : A Λ → A Γ → A Γ} (co : Continuous fun z : A Λ × A Γ => f z.1 z.2)
    (ch : ∀ x, ChartMap (f x)) (fix : ∀ x, ∀ i ∉ U, ∀ y, f x y i = y i) :
    ∃ q, ∃ h : q ≤ p, q.base = p.base ∧ ∀ x y, liftAddr h x y = f x y := by
  let bd := fun i (_ : i ∈ U) => WithTop.coe_lt_top i
  let a (x) := (p.tail x).refine small bd (ch x) (fix x)
  let q : Family D E ⊤ :=
    { base := p.base
      tail := a
      supp := fun x y => congrArg (· ∪ U) (p.supp x y)
      dom := p.dom
      cont := p.cont.comp (continuous_fst.prodMk co)
      flat := fun i ν => (p.flat i ν).comp (continuous_fst.prodMk co) }
  have h : q ≤ p := (le_same (q := q) (p := p) rfl).mpr fun x => (p.tail x).refine_le small bd (ch x) (fix x)
  exact ⟨q,h,rfl,fun x y => lift_same h rfl x y _ rfl⟩

theorem lift_rebase {a : Full D} (l : a ≤ p.base) (x y) :
    liftAddr (rebase_le l) x y = y := pull_id _ _

theorem trim_view [OrderBot Γ] (p : Family D E ⊤) (K : Coordinates Γ) (sort : K.Sorted)
    {J : A Λ → Z → Z} (co : Continuous fun z : A Λ × Z => J z.1 z.2)
    (emb : ∀ x, Iterated K.schedule (J x)) (lip : ∀ x, Tame (J x)) :
    ∃ q, ∃ h : q ≤ p, q.base = p.base ∧
      ∀ x y, K.view (liftAddr h x y) = J x (K.view y) := by
  have h : Continuous fun z : A Λ × A Γ => K.lift (J z.1) z.2 :=
    K.put_cont continuous_snd (co.comp (continuous_fst.prodMk (K.cont.comp continuous_snd)))
  obtain ⟨q,l,e,v⟩ := p.trim K.count h (fun x => K.lift_chart sort (emb x) (lip x))
    (fun _ i k y => K.outside _ _ i k)
  exact ⟨q,l,e,fun x y => by rw [v]; exact K.view_put _ _⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
