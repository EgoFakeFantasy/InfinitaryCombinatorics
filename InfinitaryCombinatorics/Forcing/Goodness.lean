import InfinitaryCombinatorics.Invariants.Strong
import Mathlib.Order.CompleteBooleanAlgebra

/-! Judah–Shelah goodness in Boolean semantics. For a response name τ,
v x denotes ‖check x R τ‖. Quantification over names is explicit, so a
result about one class of codes does not silently quantify over all names.
See Cardona–Mejía, arXiv:1703.08634, Definition 4.5. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B C X Y A D I J N : Type u} [CompleteBooleanAlgebra B]
  {R : X → Y → Prop} {S : A → D → Prop} {θ κ : Cardinal.{u}} {v : X → B}

/-- A ground set of responses captures every possible positive instance. -/
def GoodAt (R : X → Y → Prop) (θ : Cardinal.{u}) (v : X → B) : Prop :=
  ∃ H : Set Y, H.Nonempty ∧ #H < θ ∧ ∀ x, (∀ y ∈ H, ¬ R x y) → v x = ⊥

def Good (R : X → Y → Prop) (θ : Cardinal.{u}) (eval : N → X → B) : Prop :=
  ∀ τ, GoodAt R θ (eval τ)

theorem GoodAt.iff_cover : GoodAt R θ v ↔
    ∃ H : Set Y, H.Nonempty ∧ #H < θ ∧ ∀ x, v x ≠ ⊥ → ∃ y ∈ H, R x y := by
  constructor
  · rintro ⟨H,ne,small,h⟩
    refine ⟨H,ne,small,fun x hx => ?_⟩
    by_contra! n
    exact hx (h x n)
  · rintro ⟨H,ne,small,h⟩
    refine ⟨H,ne,small,fun x hx => ?_⟩
    by_contra n
    obtain ⟨y,hy,hxy⟩ := h x n
    exact hx y hy hxy

theorem GoodAt.mono (h : GoodAt R θ v) (le : θ ≤ κ) : GoodAt R κ v := by
  obtain ⟨H,ne,small,h⟩ := h
  exact ⟨H,ne,small.trans_le le,h⟩

/-- A ground GT connection can be used when its forward translation also
works on the truth values of the names being compared. -/
theorem GoodAt.pull [CompleteBooleanAlgebra C] {w : A → C}
    (h : GoodAt S θ w) (p : X → A) (q : D → Y)
    (gt : ∀ x d, S (p x) d → R x (q d))
    (pos : ∀ x, v x ≠ ⊥ → w (p x) ≠ ⊥) : GoodAt R θ v := by
  obtain ⟨H,ne,small,cover⟩ := iff_cover.mp h
  refine iff_cover.mpr ⟨q '' H,ne.image q,mk_image_le.trans_lt small,fun x hx => ?_⟩
  obtain ⟨d,hd,hit⟩ := cover _ (pos x hx)
  exact ⟨_,mem_image_of_mem _ hd,gt x d hit⟩

/-- Union of witnesses for fewer than θ many alternatives. -/
theorem good_iSup [Nonempty I] (ht : θ.IsRegular) (hi : #I < θ)
    (w : I → X → B) (h : Good R θ w) : GoodAt R θ (fun x => ⨆ i, w i x) := by
  choose H ne small esc using h
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⋃ j, H j,(ne i).mono (subset_iUnion H i),
    (card_iUnion_lt_iff_forall_of_isRegular ht hi).mpr small,fun x hx => ?_⟩
  exact iSup_eq_bot.mpr fun j => esc j x (fun y hy => hx y (mem_iUnion_of_mem j hy))

/-- At a two-stage interface the outer witness is a small set of inner names.
The only translation needed is that escaping all of them rules out the final hit. -/
theorem Good.compose [CompleteBooleanAlgebra C] {w : N → X → B}
    (h : Good R θ w) (ht : θ.IsRegular) {z : X → C}
    (outer : GoodAt (fun x τ => w τ x ≠ ⊥) θ z) : GoodAt R θ z := by
  obtain ⟨D,ne,small,esc⟩ := outer
  haveI : Nonempty D := ne.to_subtype
  obtain ⟨H,nh,sh,miss⟩ := good_iSup ht small (fun i : D => w i.val) (fun i => h i.val)
  refine ⟨H,nh,sh,fun x hx => esc x (fun τ hτ hn => ?_)⟩
  exact hn (iSup_eq_bot.mp (miss x hx) ⟨τ,hτ⟩)

/-- At singular κ only the cofinality bound on the size of the witness is used. -/
theorem GoodAt.strong {f : I → X} (h : GoodAt R θ v)
    (hf : Strong R κ f) (hk : ℵ₀ ≤ κ) (le : θ ≤ κ.ord.cof) :
    #{i | v (f i) ≠ ⊥} < κ := by
  obtain ⟨H,_,small,cover⟩ := iff_cover.mp h
  let s (y : H) := {i | R (f i) y.val}
  have sub : {i | v (f i) ≠ ⊥} ⊆ ⋃ y, s y := by
    intro i hi
    obtain ⟨y,hy,hit⟩ := cover (f i) hi
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hit⟩
  exact (mk_le_mk_of_subset sub).trans_lt
    (SmallUnions.belowCofinality (small.trans_le le) hk s (fun y => hf.2 _))

/-- No list of fewer than θ names can cover an escaping family.
The *same* ground member escapes the entire list with Boolean value one. -/
theorem Good.escapes {F : Set X} {w : N → X → B} (h : Good R θ w)
    (ht : θ.IsRegular) (hf : Escapes R θ F) (hj : #J < θ) (names : J → N) :
    ∃ x ∈ F, (⨆ j, w (names j) x) = ⊥ := by
  choose H _ small miss using h
  obtain ⟨x,hx,e⟩ := hf (⋃ j, H (names j))
    ((card_iUnion_lt_iff_forall_of_isRegular ht hj).mpr (fun j => small _))
  exact ⟨x,hx,iSup_eq_bot.mpr fun j =>
    miss _ x (fun y hy => e y (mem_iUnion_of_mem j hy))⟩

theorem Good.noCover {f : I → X} {w : N → X → B} (h : Good R θ w)
    (hf : Strong R κ f) (hk : κ.IsRegular) (le : θ ≤ κ)
    (hj : #J < #I) (names : J → N) :
    (⨅ i, ⨆ j, w (names j) (f i)) = ⊥ := by
  let s (j : J) := {i | w (names j) (f i) ≠ ⊥}
  have small (j : J) : #(s j) < κ :=
    (h (names j)).strong hf hk.aleph0_le (le.trans_eq hk.cof_ord.symm)
  have b : #(⋃ j, s j) < #I := by
    rcases hf.1.eq_or_lt with e | l
    · exact ((card_iUnion_lt_iff_forall_of_isRegular hk (hj.trans_eq e.symm)).mpr small).trans_eq e
    · exact SmallUnions.uniform hj (hk.aleph0_le.trans l.le) s l (fun j => (small j).le)
  have ex : ∃ i, i ∉ ⋃ j, s j := by
    by_contra! n
    exact b.not_ge (mk_univ (α := I) ▸
      mk_le_mk_of_subset (show (univ : Set I) ⊆ ⋃ j, s j from fun i _ => n i))
  obtain ⟨i,hi⟩ := ex
  apply bot_unique
  refine (iInf_le _ i).trans (iSup_le fun j => ?_)
  exact (show w (names j) (f i) = ⊥ from
    Classical.byContradiction fun n => hi (mem_iUnion.mpr ⟨j,n⟩)).le

end InfinitaryCombinatorics.Forcing
