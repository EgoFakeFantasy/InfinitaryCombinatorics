import Formalizations.KatetovMaximalMADSplitting.FinalRecursionInitial
import Mathlib.SetTheory.Cardinal.Regular

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
set_option linter.unusedSectionVars false
variable {E : SIndex → Set ℕ}

/-- Only the newly added primitive generators, seeds and record entries count as
new work; the monoid itself is bounded by finite words in primitive maps. -/
def Stage.CardAddedLE (b a : Stage E) (κ : Cardinal) : Prop :=
  #(b.seeds \ a.seeds : Set (Set ℕ)) ≤ κ ∧
  #(b.primitive \ a.primitive : Set (MapClass × Label)) ≤ κ ∧
  #(b.small \ a.small : Set (Set ℕ × Label)) ≤ κ

def Stage.CardAddedLT (b a : Stage E) (κ : Cardinal) : Prop :=
  #(b.seeds \ a.seeds : Set (Set ℕ)) < κ ∧
  #(b.primitive \ a.primitive : Set (MapClass × Label)) < κ ∧
  #(b.small \ a.small : Set (Set ℕ × Label)) < κ

theorem Stage.cardAddedLE_refl (a : Stage E) (κ : Cardinal) : a.CardAddedLE a κ := by
  simp [Stage.CardAddedLE]

theorem Stage.cardAddedLT_refl (a : Stage E) {κ : Cardinal} (hκ : 0 < κ) :
    a.CardAddedLT a κ := by
  simp [Stage.CardAddedLT,hκ]

theorem Stage.monoid_card (a : Stage E) {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (hprim : #a.primitive ≤ κ) : #a.P ≤ κ := by
  classical
  let G : Set MapClass := insert 1 (Prod.fst '' a.primitive)
  have hG : #G ≤ κ := by
    calc
      #G ≤ #({1} : Set MapClass) + #(Prod.fst '' a.primitive) := by
        exact mk_union_le _ _
      _ ≤ κ + κ := add_le_add (by simpa using Cardinal.one_le_aleph0.trans hκ)
        (mk_image_le.trans hprim)
      _ = κ := Cardinal.add_eq_self hκ
  let : Nonempty G := ⟨⟨1,mem_insert _ _⟩⟩
  have hex : ∀ l : List MapClass, (∀ m ∈ l,m ∈ G) →
      ∃ l' : List G, l'.map Subtype.val = l := by
    intro l hl
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons m ms ih =>
      have hm : m ∈ G := hl m (List.mem_cons_self)
      obtain ⟨r,hr⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact ⟨⟨m,hm⟩::r,by simp [hr]⟩
  have hword : ∀ p : a.P, ∃ l : List G, (l.map Subtype.val).prod = p.val := by
    intro p
    obtain ⟨l,hl,hprod⟩ := a.generates p
    obtain ⟨r,hr⟩ := hex l (fun m hm => by
      obtain ⟨t,ht⟩ := hl m hm
      exact mem_insert_of_mem _ ⟨(m,t),ht,rfl⟩)
    exact ⟨r,hr ▸ hprod⟩
  choose f hf using hword
  have hinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact (hf p).symm.trans ((congrArg (fun l : List G => (l.map Subtype.val).prod) h).trans (hf q))
  exact (mk_le_of_injective hinj).trans (by
    rw [Cardinal.mk_list_eq_max]
    exact max_le hκ hG)

theorem Stage.cardLE_of_records (a : Stage E) {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (hs : #a.seeds ≤ κ) (hp : #a.primitive ≤ κ) (hc : #a.small ≤ κ) :
    a.CardLE κ := ⟨a.monoid_card hκ hp,hs,hp,hc⟩

private theorem card_le_of_diff {X : Type} {A B : Set X} {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hDiff : #(B \ A : Set X) ≤ κ) : #B ≤ κ := by
  calc
    #B ≤ #(A ∪ (B \ A) : Set X) := mk_le_mk_of_subset (by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩)
    _ ≤ #A + #(B \ A : Set X) := mk_union_le _ _
    _ ≤ κ + κ := add_le_add hA hDiff
    _ = κ := Cardinal.add_eq_self hκ

theorem Stage.cardLE_step {a b : Stage E} {κ θ : Cardinal} (hθ : ℵ₀ ≤ θ)
    (hκ : κ ≤ θ) (ha : a.CardLE θ) (hb : b.CardAddedLE a κ) : b.CardLE θ :=
  b.cardLE_of_records hθ
    (card_le_of_diff hθ ha.2.1 (hb.1.trans hκ))
    (card_le_of_diff hθ ha.2.2.1 (hb.2.1.trans hκ))
    (card_le_of_diff hθ ha.2.2.2 (hb.2.2.trans hκ))

theorem Stage.cardLE_mono {a : Stage E} {κ θ : Cardinal} (h : a.CardLE κ) (hκ : κ ≤ θ) :
    a.CardLE θ := ⟨h.1.trans hκ,h.2.1.trans hκ,h.2.2.1.trans hκ,h.2.2.2.trans hκ⟩

theorem Stage.cardLE_small {a : Stage E} {κ : Cardinal} (h : a.CardLE κ) (hκ : κ < 𝔠) :
    a.Small := ⟨h.1.trans_lt hκ,h.2.1.trans_lt hκ,h.2.2.1.trans_lt hκ,h.2.2.2.trans_lt hκ⟩

private theorem card_union_bound {I X : Type} (f : I → Set X) {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hf : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ := by
  calc
    _ ≤ Cardinal.sum (fun i => #(f i)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : I => κ) := Cardinal.sum_le_sum _ _ hf
    _ = #I * κ := by rw [Cardinal.sum_const,Cardinal.lift_id,Cardinal.lift_id]
    _ ≤ max (max #I κ) ℵ₀ := Cardinal.mul_le_max _ _
    _ = κ := by rw [max_eq_right hI,max_eq_left hκ]

theorem StageChain.union_cardLE {ι : Type} [LinearOrder ι] [Nonempty ι]
    (C : StageChain E ι) {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (hI : #ι ≤ κ)
    (h : ∀ i, (C.stage i).CardLE κ) : C.union.CardLE κ :=
  C.union.cardLE_of_records hκ
    (card_union_bound _ hκ hI (fun i => (h i).2.1))
    (card_union_bound _ hκ hI (fun i => (h i).2.2.1))
    (card_union_bound _ hκ hI (fun i => (h i).2.2.2))

theorem Stage.small_step {a b : Stage E} (ha : a.Small) (hb : b.CardAddedLT a 𝔠) :
    b.Small := by
  let θ : Cardinal := max ℵ₀
    (max #a.P (max #a.seeds (max #a.primitive (max #a.small
      (max #(b.seeds \ a.seeds : Set (Set ℕ))
        (max #(b.primitive \ a.primitive : Set (MapClass × Label))
          #(b.small \ a.small : Set (Set ℕ × Label))))))))
  have hθ : θ < 𝔠 := by
    simp only [θ,max_lt_iff]
    exact ⟨aleph0_lt_continuum,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hb.1,hb.2.1,hb.2.2⟩
  have haθ : a.CardLE θ := by
    dsimp [Stage.CardLE,θ]
    exact ⟨le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))⟩
  have hbθ : b.CardAddedLE a θ := by
    dsimp [Stage.CardAddedLE,θ]
    exact ⟨le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))⟩
  exact Stage.cardLE_small (Stage.cardLE_step (le_max_left _ _) le_rfl haθ hbθ) hθ

theorem StageChain.union_small_regular {ι : Type} [LinearOrder ι] [Nonempty ι]
    (C : StageChain E ι) (hc : (𝔠 : Cardinal.{0}).IsRegular) (hι : #ι < 𝔠)
    (h : ∀ i, (C.stage i).Small) : C.union.Small := by
  refine ⟨?_,?_,?_,?_⟩
  · exact Cardinal.mk_iUnion_le_sum_mk.trans_lt
      (Cardinal.sum_lt_of_isRegular hc hι (fun i => (h i).1))
  · exact Cardinal.mk_iUnion_le_sum_mk.trans_lt
      (Cardinal.sum_lt_of_isRegular hc hι (fun i => (h i).2.1))
  · exact Cardinal.mk_iUnion_le_sum_mk.trans_lt
      (Cardinal.sum_lt_of_isRegular hc hι (fun i => (h i).2.2.1))
  · exact Cardinal.mk_iUnion_le_sum_mk.trans_lt
      (Cardinal.sum_lt_of_isRegular hc hι (fun i => (h i).2.2.2))

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
