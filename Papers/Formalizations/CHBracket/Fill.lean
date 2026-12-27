import Formalizations.CHBracket.RelativePaste
import Formalizations.CHBracket.FusionSupport

/-!
# Completing a family to uniform domains

Adding unused slots with their default values and marking additional
coordinates does not change the address map. This works just as well
for an arbitrary jointly continuous family with countable total support.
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

theorem complete_restricted (a : Full D) (t : A Λ → Full E)
    (small : (⋃ x, (t x).supp).Countable) (count : (⋃ x, (t x).dom).Countable)
    (co : Continuous fun z : A Λ × A Γ => (t z.1).f z.2)
    (fl : ∀ i ν, Flat fun z : A Λ × A Γ => (t z.1).pay i ν z.2) :
    ∃ p : Family D E ⊤, p.base = a ∧ (∀ x, ∀ g, Plan.Pure g (t x) (p.tail x)) ∧
      ∀ R : Restriction E, (∀ x, R.Holds (t x)) → (∀ x, R.Holds (p.tail x)) := by
  let w (x) : Full E :=
    { t x with
      supp := ⋃ y, (t y).supp
      small := small
      bounded := fun _ _ => WithTop.coe_lt_top _
      fixed := fun i h => (t x).fixed i (fun u => h (mem_iUnion_of_mem x u))
      dom := ⋃ y, (t y).dom
      count := count
      active := by
        intro b h
        obtain ⟨y,hy⟩ := mem_iUnion.mp h
        exact mem_iUnion_of_mem y ((t y).active _ hy)
      unused := fun i ν h => (t x).unused i ν (fun u => h (mem_iUnion_of_mem x u)) }
  have l (x) : w x ≤ t x :=
    ⟨subset_iUnion (fun y => (t y).supp) x,subset_iUnion (fun y => (t y).dom) x,fun y => ⟨y,rfl,fun _ _ _ => rfl⟩⟩
  have ok (R : Restriction E) (h : ∀ x, R.Holds (t x)) (x) : R.Holds (w x) :=
    ⟨iUnion_subset (fun y => (h y).subset),(h x).outputs,(h x).payments,(h x).values⟩
  refine ⟨⟨a,w,fun _ _ => rfl,fun _ _ => rfl,co,fl⟩,rfl,fun x g =>
    ⟨l x,fun y i _ => ?_⟩,ok⟩
  have e : Plan.pull (l x) y = y := (t x).chart.inj (Plan.apply_pull (l x) y)
  rw [e]

theorem complete (a : Full D) (t : A Λ → Full E)
    (small : (⋃ x, (t x).supp).Countable) (count : (⋃ x, (t x).dom).Countable)
    (co : Continuous fun z : A Λ × A Γ => (t z.1).f z.2)
    (fl : ∀ i ν, Flat fun z : A Λ × A Γ => (t z.1).pay i ν z.2) :
    ∃ p : Family D E ⊤, p.base = a ∧ ∀ x, ∀ g, Plan.Pure g (t x) (p.tail x) := by
  obtain ⟨p,h,u,_⟩ := complete_restricted a t small count co fl
  exact ⟨p,h,u⟩

theorem select (p q : Family D E ⊤) (a : Full D)
    {f g : A Λ → A Λ} (hf : Continuous f) (hg : Continuous g) {B : A Λ → Prop}
    (test : Flat B) :
    ∃ w : Family D E ⊤, w.base = a ∧
      (∀ x, B x → ∀ h, Plan.Pure h (p.tail (f x)) (w.tail x)) ∧
      (∀ x, ¬ B x → ∀ h, Plan.Pure h (q.tail (g x)) (w.tail x)) := by
  let b (x) := if B x then p.tail (f x) else q.tail (g x)
  have sm : (⋃ x, (b x).supp).Countable := by
    refine ((p.tail default).small.union (q.tail default).small).mono (iUnion_subset fun x => ?_)
    by_cases h : B x
    · rw [show b x = p.tail (f x) from ite_eq_left h,p.supp (f x) default]; exact subset_union_left
    rw [show b x = q.tail (g x) from ite_eq_right h,q.supp (g x) default]; exact subset_union_right
  have ct : (⋃ x, (b x).dom).Countable := by
    refine ((p.tail default).count.union (q.tail default).count).mono (iUnion_subset fun x => ?_)
    by_cases h : B x
    · rw [show b x = p.tail (f x) from ite_eq_left h,p.dom (f x) default]; exact subset_union_left
    rw [show b x = q.tail (g x) from ite_eq_right h,q.dom (g x) default]; exact subset_union_right
  have co : Continuous fun z : A Λ × A Γ => (b z.1).f z.2 := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases h : B z.1
    · refine (p.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd)).continuousAt.congr ?_
      filter_upwards [test.comp continuous_fst z] with v e
      rw [show b v.1 = _ from ite_eq_left (show B v.1 from (show B v.1 = B z.1 from e).symm ▸ h)]
      rfl
    refine (q.cont.comp ((hg.comp continuous_fst).prodMk continuous_snd)).continuousAt.congr ?_
    filter_upwards [test.comp continuous_fst z] with v e
    rw [show b v.1 = _ from ite_eq_right (show ¬ B v.1 from (show B v.1 = B z.1 from e).symm ▸ h)]
    rfl
  have fl (i ν) : Flat fun z : A Λ × A Γ => (b z.1).pay i ν z.2 := by
    intro z
    filter_upwards [test.comp continuous_fst z,
      (p.flat i ν).comp ((hf.comp continuous_fst).prodMk continuous_snd) z,
      (q.flat i ν).comp ((hg.comp continuous_fst).prodMk continuous_snd) z] with v e u l
    simp only [b,show B v.1 = B z.1 from e]
    split
    · exact u
    exact l
  obtain ⟨w,eq,h⟩ := complete a b sm ct co fl
  exact ⟨w,eq,fun x hx => by simpa only [b,ite_eq_left hx] using h x,
    fun x hx => by simpa only [b,ite_eq_right hx] using h x⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
