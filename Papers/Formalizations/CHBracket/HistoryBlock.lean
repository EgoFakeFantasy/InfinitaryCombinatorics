import Formalizations.CHBracket.Runs

/-!
# Histories of conditions given by incompatible ground pieces

Only comparisons on common ground refinements are required. The
interval of protected stages has an open right endpoint before a
move, and a closed right endpoint afterwards.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

open Schedule Plan
variable {goal η : OmegaOne}

namespace HistoryBlock
open Family
variable {a : Full D}

abbrev Mix (a : Full D) (E : Γ → Type) [∀ i, Inhabited (E i)] :=
  Block a (fun t : Family D E ⊤ => t.base)

variable {p q r : Family D E ⊤} {H : Past η (Mix a E)}

def Below (W : Mix a E) (r : Family D E ⊤) :=
  ∀ t ∈ W.parts, ∀ d : Full D, ∀ l : d ≤ t.base, ∀ k : d ≤ r.base, ∀ x,
    r.tail (pull k x) ≤ t.tail (pull l x)

def Retains (V W : Mix a E) (r : Family D E ⊤) (m : ℕ) :=
  ∀ t ∈ V.parts, ∀ s ∈ W.parts, ∀ d : Full D, d ≤ t.base →
    ∀ l : d ≤ s.base, ∀ k : d ≤ r.base, ∀ x,
      Plan.Pure ((t.tail default).listing m,m) (s.tail (pull l x)) (r.tail (pull k x))

structure StageOK (goal : OmegaOne) (H : Past η (Mix a E)) (r : Family D E ⊤)
    (closed : Prop) : Prop where
  before : ∀ i, Below (H i) r
  preserve : ∀ i j, i ≤ j → ∀ m, Schedule.rank goal i.val ≤ m →
    ProtectedBefore goal j.val η m → (closed → m ≤ Schedule.rank goal η) →
      Retains (H i) (H j) r m

def Legal (goal : OmegaOne) (H : Past η (Mix a E)) :=
  ∀ i, ∀ r ∈ (H i).parts, StageOK goal (earlier H i) r True

theorem Below.down {W : Mix a E} (h : Below W q) (u : r ≤ q) : Below W r := by
  intro t ht d l k x
  have w := h t ht d l (k.trans (base_mono u)) x
  rw [pull_comp k (base_mono u)] at w
  exact (tail_mono u _).trans w

theorem Below.restrict {W : Mix a E} (h : Below W q) (m : r ∈ W.parts)
    {d : Full D} (l : d ≤ r.base) (k : d ≤ q.base) : q.rebase k ≤ r :=
  ⟨l,h r m d l k⟩

theorem StageOK.rebase {c : Prop} (h : StageOK goal H q c) {d : Full D}
    (l : d ≤ q.base) : StageOK goal H (q.rebase l) c := by
  refine ⟨fun i => (h.before i).down (rebase_le l),?_⟩
  intro i j le m rk hi top t mem s hs b bt bs bd x
  have u := h.preserve i j le m rk hi top t mem s hs b bt bs (bd.trans l) x
  rw [pull_comp bd l] at u
  exact u

theorem Legal.desc (h : Legal goal H) {i j : Iio η} (u : i ≤ j)
    {r : Family D E ⊤} (m : r ∈ (H j).parts) : Below (H i) r := by
  rcases u.eq_or_lt with rfl|l
  · intro t ht d b c x
    have e := (H i).unique _ ht _ m ⟨d,b,c⟩
    subst t
    exact le_rfl
  exact (h j _ m).before ⟨i.val,l⟩

theorem Legal.keep (h : Legal goal H) (i j k : Iio η) (u : i ≤ j) (v : j ≤ k)
    (m : ℕ) (l : Schedule.rank goal i.val ≤ m) (t : Protected goal j.val k.val m)
    {r : Family D E ⊤} (e : r ∈ (H k).parts) : Retains (H i) (H j) r m := by
  rcases v.eq_or_lt with rfl|lt
  · intro _ _ w hw d _ b c x
    have eq := (H j).unique _ hw _ e ⟨d,b,c⟩
    subst w
    exact .refl _ _
  exact (h k _ e).preserve ⟨i.val,u.trans_lt lt⟩ ⟨j.val,lt⟩ u m l
    (fun _ a b => t _ a b.le) (fun _ => t _ lt le_rfl)

theorem Legal.run (h : Legal goal H) {b : Full D} (w : ∀ i, ReadsBlock b (H i)) (x : A Λ) :
    Run goal (fun i => (w i).fibre x) := by
  have eq (j : Iio η) (d : Full D) (y) (hd : d.f y = b.f x)
      (l : d ≤ ((w j).pick x).base) : (w j).arg x = pull l y := by
    apply ((w j).pick x).base.chart.inj
    rw [apply_pull,hd]
    exact (w j).output x
  constructor
  · intro i j le
    obtain ⟨d,y,hd,u,v,_⟩ :=
      scope_three ((w i).sees x) ((w j).sees x) ((w j).sees x)
    simp only [ReadsBlock.fibre,eq i d y hd u,eq j d y hd v]
    exact h.desc le ((w j).mem x) _ ((w i).mem x) d u v y
  intro i j k u v m rk ok
  obtain ⟨d,y,hd,l₁,l₂,l₃⟩ :=
    scope_three ((w i).sees x) ((w j).sees x) ((w k).sees x)
  have t := h.keep i j k u v m rk ok ((w k).mem x) _ ((w i).mem x) _
    ((w j).mem x) d l₁ l₂ l₃ y
  simp only [ReadsBlock.fibre,eq j d y hd l₂,eq k d y hd l₃]
  rw [listing_same (((w i).pick x).supp _ default)]
  exact t

end HistoryBlock

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
