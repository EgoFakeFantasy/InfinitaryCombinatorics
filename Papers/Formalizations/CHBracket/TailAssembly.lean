import Formalizations.CHBracket.FaceTable

/-!
# A common continuation for all the choices on the front

Take the union of the countable domains, retaining the prescribed
values on each branch. Every restricted condition then extends the
corresponding entry in the table.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

namespace Table
variable (T : Table p s t S n) [WellFoundedLT Λ]

def join : Plan D t where
  supp := ⋃ a, (T.row a).supp
  small := countable_iUnion fun a => (T.row a).small
  bounded := by
    intro i h
    obtain ⟨a,l⟩ := mem_iUnion.mp h
    exact (T.row a).bounded i l
  f := T.out
  chart := T.triangular
  fixed := by
    intro i h x
    have no : i ∉ S := by
      intro e
      have m : i ∈ ((T.row default).cut s).supp := by
        rw [T.prior]
        exact ⟨.inr e,T.bound _ e⟩
      exact h (mem_iUnion.mpr ⟨_,m.1⟩)
    exact ((T.row _).fixed i (fun l => h (mem_iUnion.mpr ⟨_,l⟩)) _).trans (ite_eq_right no)
  dom := ⋃ a, (T.row a).dom
  count := countable_iUnion fun a => (T.row a).count
  active := by
    intro v h
    obtain ⟨a,e⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨a,(T.row a).active v e⟩
  pay := T.payment
  unused i ν h x :=
    (T.row _).unused i ν (fun l => h (mem_iUnion.mpr ⟨_,l⟩)) _
  early := T.early_pay
  flat := T.local_pay

theorem same : T.join.cut s = p.cut s := by
  apply Plan.ext
  · ext i
    constructor
    · rintro ⟨h,l⟩
      obtain ⟨a,e⟩ := mem_iUnion.mp h
      have m : i ∈ ((T.row a).cut s).supp := ⟨e,l⟩
      rw [T.prior] at m
      exact ⟨m.1.elim id (fun l => T.used l),l⟩
    · rintro ⟨h,l⟩
      have m : i ∈ ((T.row default).cut s).supp := by
        rw [T.prior]
        exact ⟨.inl h,l⟩
      exact ⟨mem_iUnion.mpr ⟨_,m.1⟩,l⟩
  · funext x i
    by_cases h : (i : WithTop Λ) < s
    · rw [cut_f _ h,cut_f _ h]
      exact T.first h x
    simp [cut,trim,h]
  · ext a
    constructor
    · rintro ⟨h,l⟩
      obtain ⟨b,e⟩ := mem_iUnion.mp h
      have m : a ∈ ((T.row b).cut s).dom := ⟨e,l⟩
      rw [T.prior] at m
      exact m
    · rintro ⟨h,l⟩
      have m : a ∈ ((T.row default).cut s).dom := by
        rw [T.prior]
        exact ⟨h,l⟩
      exact ⟨mem_iUnion.mpr ⟨_,m.1⟩,l⟩
  funext i ν x
  by_cases h : (i : WithTop Λ) < s
  · rw [cut_pay _ h,cut_pay _ h]
    exact T.paid h ν x
  simp [cut,h]

theorem realize (a : Assignment S n) : face S a (T.join.cut ⊤) ≤ (T.row a).cut ⊤ := by
  have stamp' (x : A Λ) : pattern S n (tag S (full a) x) = a := by
    funext i
    exact (tag_fits S (full a) x i i.property).trans (dite_eq_left i.property)
  refine ⟨fun i e => .inl ⟨mem_iUnion.mpr ⟨a,e.1⟩,e.2⟩,
    fun i e => ⟨mem_iUnion.mpr ⟨a,e.1⟩,e.2⟩,fun x => ⟨x,?_,?_⟩⟩
  · funext i
    change _ = (T.join.cut ⊤).f (tag S (full a) x) i
    rw [cut_f _ (WithTop.coe_lt_top i),cut_f _ (WithTop.coe_lt_top i)]
    change _ = T.out (tag S (full a) x) i
    rw [out,stamp',untag_tag]
  intro i ν _
  change _ = (T.join.cut ⊤).pay i ν (tag S (full a) x)
  rw [cut_pay _ (WithTop.coe_lt_top i),cut_pay _ (WithTop.coe_lt_top i)]
  change _ = T.payment i ν (tag S (full a) x)
  rw [payment,stamp',untag_tag]

end Table

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
