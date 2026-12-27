import Formalizations.CHBracket.Represent

/-!
# Truncation in the coordinate tables

The result of a cut is padded with the identity. It is again a full
plan. Padding makes all comparisons take place in a single ground
type, even when the cut coordinate varies with the row.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)]

def prefixPlan (u : WithTop Λ) (p : Full D) : Full D := (p.cut u).cut ⊤

@[simp] theorem prefix_supp (u : WithTop Λ) (p : Full D) (i) :
    i ∈ (prefixPlan u p).supp ↔ i ∈ p.supp ∧ (i : WithTop Λ) < u := by
  simp [prefixPlan,Plan.cut]

@[simp] theorem prefix_dom (u : WithTop Λ) (p : Full D) (i ν) :
    (i,ν) ∈ (prefixPlan u p).dom ↔ (i,ν) ∈ p.dom ∧ (i : WithTop Λ) < u := by
  simp [prefixPlan,Plan.cut]

theorem prefix_out (u : WithTop Λ) (p : Full D) (x i) :
    (prefixPlan u p).f x i = if (i : WithTop Λ) < u then p.f x i else x i := by
  rw [prefixPlan,Plan.cut_f _ (WithTop.coe_lt_top _)]
  rfl

theorem prefix_pay (u : WithTop Λ) (p : Full D) (i ν x) :
    (prefixPlan u p).pay i ν x =
      if (i : WithTop Λ) < u then p.pay i ν x else default := by
  rw [prefixPlan,Plan.cut_pay _ (WithTop.coe_lt_top _)]
  simp only [Plan.cut]
  split <;> rfl

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}
open Plan


theorem Controls.truncate (h : Controls p S) (u : WithTop Λ) :
    Controls (prefixPlan u p) S where
  zero := h.zero
  supp i hi := h.supp ((prefix_supp _ _ _).mp hi).1
  outputs x y e i hi := by rw [prefix_out,prefix_out,h.outputs _ _ e hi,e hi]
  payments x y e i ν := by rw [prefix_pay,prefix_pay,h.payments _ _ e]
  values i ν x := by
    rw [prefix_pay]
    split
    · exact h.values _ _ _
    exact h.zero

theorem Moves.truncate (m : Moves p q S e) {u : WithTop Λ} {v : WithTop Γ}
    (ok : ∀ i ∈ S, (e i : WithTop Γ) < v ↔ (i : WithTop Λ) < u) :
    Moves (prefixPlan u p) (prefixPlan v q) S e where
  src := m.src.truncate u
  into := m.into
  supp := by
    ext j
    rw [prefix_supp,m.supp]
    constructor
    · rintro ⟨⟨i,h,rfl⟩,l⟩
      exact ⟨i,(prefix_supp _ _ _).mpr ⟨h,(ok i (m.src.supp h)).mp l⟩,rfl⟩
    rintro ⟨i,h,rfl⟩
    obtain ⟨a,b⟩ := (prefix_supp _ _ _).mp h
    exact ⟨⟨i,a,rfl⟩,(ok i (m.src.supp a)).mpr b⟩
  dom := by
    ext ⟨j,ν⟩
    rw [prefix_dom,m.dom]
    constructor
    · rintro ⟨⟨⟨i,μ⟩,h,eq⟩,l⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨(i,μ),(prefix_dom _ _ _ _).mpr ⟨h,(ok i (m.src.supp (p.active _ h))).mp l⟩,rfl⟩
    rintro ⟨⟨i,μ⟩,h,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨a,b⟩ := (prefix_dom _ _ _ _).mp h
    exact ⟨⟨(i,μ),a,rfl⟩,(ok i (m.src.supp (p.active _ a))).mpr b⟩
  out x y c i hi := by simp only [prefix_out,ok i hi,m.out _ _ c i hi,c _ hi]
  pay x y c i hi ν := by
    simp only [prefix_pay,ok i hi]
    split
    · exact m.pay _ _ c _ hi _
    exact m.into.zero

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
