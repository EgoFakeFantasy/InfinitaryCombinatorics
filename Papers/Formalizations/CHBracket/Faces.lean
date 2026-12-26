import Formalizations.CHBracket.Splice

/-!
# Finite address faces of the concrete iteration

All finite sets are allowed, including coordinates not yet used by
the condition. Restricting such a coordinate never marks a payment.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {n : ℕ}

def Fits (S : Finset Λ) (w : Λ → Word n) (x : A Λ) : Prop :=
  ∀ i ∈ S, clip n (x i) = w i

def tag (S : Finset Λ) (w : Λ → Word n) (x : A Λ) : A Λ :=
  fun i => if i ∈ S then prepend (w i) (x i) else x i

def untag (S : Finset Λ) (n : ℕ) (x : A Λ) : A Λ :=
  fun i => if i ∈ S then remove n (x i) else x i

variable {S T : Finset Λ} {w v : Λ → Word n} {x : A Λ}

theorem tag_fits (S : Finset Λ) (w : Λ → Word n) (x : A Λ) : Fits S w (tag S w x) := by
  intro i hi
  simp [tag,hi]

theorem Fits.inverse (e : Fits S w x) : tag S w (untag S n x) = x := by
  funext i
  by_cases hi : i ∈ S
  · simp [tag,untag,hi,← e i hi]
  simp [tag,untag,hi]

theorem tag_chart (S : Finset Λ) (w : Λ → Word n) : ChartMap (tag S w) where
  cont := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S
    · simp only [tag,ite_eq_left hi]
      exact (prepend.cont _).comp (continuous_apply i)
    simp only [tag,ite_eq_right hi]
    exact continuous_apply i
  atCut := by
    intro x y i
    constructor
    · intro h j l
      by_cases hj : j ∈ S
      · exact prepend.inj (w j) (by simpa only [tag,ite_eq_left hj] using h j l)
      simpa only [tag,ite_eq_right hj] using h j l
    exact fun e j l => by simp [tag,e j l]
  lip := by
    intro x y i m _ e
    by_cases hi : i ∈ S
    · simpa only [tag,ite_eq_left hi] using prepend.lip (w i) e
    simpa only [tag,ite_eq_right hi] using e

abbrev Full (D : Λ → Type) [∀ i, Inhabited (D i)] := Plan D ⊤

namespace Plan
variable {p q r : Full D}

def part (p : Full D) (S : Finset Λ) (w : Λ → Word n) : Full D :=
  p.refine S.countable_toSet (fun _ _ => WithTop.coe_lt_top _) (tag_chart S w)
    (fun _ h _ => ite_eq_right h)

theorem part_le (p : Full D) (S : Finset Λ) (w : Λ → Word n) : p.part S w ≤ p :=
  p.refine_le S.countable_toSet (fun _ _ => WithTop.coe_lt_top _) (tag_chart S w) _

theorem part_iff (h : q ≤ p) (incl : ↑S ⊆ q.supp) :
    q ≤ p.part S w ↔ ∀ x, Fits S w (pull h x) := by
  constructor
  · intro le x
    obtain ⟨y,e,_⟩ := Extends.branch le x
    have eq : pull h x = tag S w y := p.chart.inj ((apply_pull h x).trans e.symm)
    rw [eq]
    exact tag_fits _ _ _
  intro ok
  refine ⟨union_subset (Extends.supp h) incl,(show p.dom ⊆ q.dom from Extends.dom h),
    fun x => ⟨untag S n (pull h x),?_,?_⟩⟩
  · change p.f (tag S w _) = _
    rw [(ok x).inverse,apply_pull]
  intro i ν e
  change p.pay i ν (tag S w _) = _
  rw [(ok x).inverse,pay_pull h _ _ _ e]

theorem fits_of_part (h : q ≤ p.part S w) (x : A Λ) :
    Fits S w (pull (h.trans (part_le _ _ _)) x) :=
  (part_iff (h.trans (part_le _ _ _))
    (subset_union_right.trans (Extends.supp h))).mp h x

theorem part_self (p : Full D) (w : Λ → Word n) : p.part ∅ w = p := by
  have e : tag ∅ w = id := by funext x i; simp [tag]
  apply Plan.ext
  · change p.supp ∪ ↑(∅ : Finset Λ) = p.supp
    simp
  · exact congrArg (fun g => p.f ∘ g) e
  · rfl
  funext i ν
  exact congrArg (fun g => p.pay i ν ∘ g) e

theorem part_add (p : Full D) {i : Λ} (hi : i ∉ S) (w : Λ → Word n) (b : Word n) :
    (p.part S w).part {i} (fun _ => b) = p.part (insert i S) (Function.update w i b) := by
  have eq : tag S w ∘ tag {i} (fun _ => b) = tag (insert i S) (Function.update w i b) := by
    funext x k
    by_cases e : k = i
    · subst k
      simp [tag,hi]
    simp [tag,e]
  apply Plan.ext
  · change p.supp ∪ (↑S : Set Λ) ∪ ↑({i} : Finset Λ) = p.supp ∪ ↑(insert i S)
    ext k
    simp only [mem_union,Finset.mem_coe,Finset.mem_singleton,Finset.mem_insert]
    tauto
  · exact congrArg (fun g => p.f ∘ g) eq
  · rfl
  funext k ν
  exact congrArg (fun g => p.pay k ν ∘ g) eq

/-- Preservation is stated using the actual parameter changes. -/
def Pure (g : Guard Λ) (p q : Full D) : Prop :=
  ∃ h : q ≤ p, ∀ x i, i ∈ g.1 → Agree g.2 (x i) (pull h x i)

namespace Pure
variable {g : Guard Λ}

theorem sub (e : Pure g p q) : q ≤ p := e.choose

theorem agree (e : Pure g p q) (x : A Λ) (i : Λ) (hi : i ∈ g.1) :
    Agree g.2 (x i) (pull e.sub x i) := e.choose_spec x i hi

theorem refl (g : Guard Λ) (p : Full D) : Pure g p p :=
  ⟨le_rfl,fun _ _ _ => by rw [pull_id]⟩

theorem trans (u : Pure g p q) (v : Pure g q r) : Pure g p r :=
  ⟨v.sub.trans u.sub,fun x i hi => by
    rw [pull_comp v.sub u.sub]
    exact (v.agree x i hi).trans (u.agree _ i hi)⟩

theorem reduce (u : Pure g p q) {S : Finset Λ} (e : S ⊆ g.1) {m : ℕ} (l : m ≤ g.2) :
    Pure (S,m) p q := ⟨u.sub,fun x i hi => (u.agree x i (e hi)).shorten l⟩

theorem keep (u : Pure (S,n) p q) (w : Λ → Word n) :
    q.part S w ≤ p.part S w := by
  have l := (q.part_le S w).trans u.sub
  refine (part_iff l subset_union_right).mpr fun x i hi => ?_
  have eq : pull l x = pull u.sub (tag S w x) := p.chart.inj
    ((apply_pull l x).trans (apply_pull u.sub (tag S w x)).symm)
  rw [eq]
  exact (u.agree _ i hi).clip_eq.symm.trans (tag_fits S w x i hi)

end Pure
end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
