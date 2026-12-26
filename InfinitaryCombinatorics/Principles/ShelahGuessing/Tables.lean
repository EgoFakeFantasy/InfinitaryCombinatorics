import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial
import InfinitaryCombinatorics.Principles.ShelahGuessing.Cuts

/-! # From countable tables to guessing rows

A table is available from its stated stage onward. We keep the bound on
all earlier tables relative to the *current* stage, so a singular ambient
cardinal causes no problem.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u
variable {X Y : Type u} {κ μ : Cardinal.{u}}

theorem union_le {f : X → Set Y} (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ)
    (hf : ∀ x, #(f x) ≤ κ) : #(⋃ x, f x) ≤ κ :=
  (mk_iUnion_le _).trans (Cardinal.mul_le_of_le hk hx (ciSup_le' hf))

/-- Raw tables may be finite and may have a maximum. A hit will be
trimmed to an infinite interval without a greatest element. -/
structure Tables (κ : Cardinal.{u}) (E : Set (Point μ))
    (F : Point μ → Set (Set (Point μ))) : Prop where
  shape : ∀ x, ∀ T ∈ F x, T ⊆ Iio x ∧ #T ≤ ℵ₀
  width : ∀ j ∈ E, ∀ x ≤ j, #(F x) ≤ #(Iio j)
  hit : ∀ j ∈ E, ∀ A ⊆ Iio j, #A = κ →
    ∃ T ∈ F j, ℵ₀ ≤ #(T ∩ A : Set (Point μ))
  early : ∀ w : Set (Point μ), typeLT w = κ.ord → ∀ γ, IsLUB w γ →
    γ ∈ StrictLimitPoints E →
    ∃ x < γ, ∃ T ∈ F x, ℵ₀ ≤ #(T ∩ w : Set (Point μ))

/-- All usable intervals of all tables supplied by stage j. -/
def rows [LinearOrder X] (F : X → Set (Set X)) (j : X) : Set (Set X) :=
  ⋃ x : Iic j, ⋃ T : F x.val, cuts T.val

theorem mem_rows [LinearOrder X] {F : X → Set (Set X)} {j : X} {t : Set X} :
    t ∈ rows F j ↔ ∃ x ≤ j, ∃ T ∈ F x, t ∈ cuts T := by
  simp only [rows,mem_iUnion,Subtype.exists,mem_Iic,exists_prop]

theorem Tables.guesses {E : Set (Point μ)} {F : Point μ → Set (Set (Point μ))}
    (h : Tables κ E F) (hc : ℵ₀ < κ.ord.cof) (he : IsClub E)
    (hm : ∀ j ∈ E, ℵ₀ ≤ #(Iio j) ∧ ∃ ξ : Ordinal.{u},
      typein LT.lt j = (#(Iio j)).ord * ξ) :
    Guesses μ κ E (rows F) := by
  refine ⟨he,hm,?_,?_,?_,?_,?_⟩
  · intro j _ t ht
    obtain ⟨x,hx,T,hT,hc'⟩ := mem_rows.mp ht
    obtain ⟨hst,hcnt,hmax⟩ := cuts_spec hc'
    exact ⟨hst.trans ((h.shape x T hT).1.trans (Iio_subset_Iio hx)),hcnt,hmax⟩
  · intro i _ j _ hij t ht
    obtain ⟨x,hx,T,hT,hc'⟩ := mem_rows.mp ht
    exact mem_rows.mpr ⟨x,hx.trans hij.le,T,hT,hc'⟩
  · intro j hj
    have hi := (hm j hj).1
    refine lt_of_le_of_lt ?_ (size_below j)
    exact union_le hi (size_to j hi).le fun x =>
      union_le hi (h.width j hj x.val x.property) fun T =>
        (cuts_size (h.shape x.val T.val T.property).2).trans hi
  · intro w hw γ hs ha
    obtain ⟨x,hx,T,hT,hbig⟩ := h.early w hw γ hs ha
    have hcf := hc.trans_eq (test_limit hw hc.le hs).2.2.symm
    obtain ⟨j,hj,hxj,hjγ⟩ := acc_between ha hcf hx
    obtain ⟨t,ht,hmeet⟩ := cut_hit_unrestricted (h.shape x T hT).2 hbig
    exact ⟨j,hj,hjγ,t,mem_rows.mpr ⟨x,hxj.le,T,hT,ht⟩,size_cut hw hs hjγ,hmeet⟩
  · intro i _ j hj w hw hot
    have hk := (Ordinal.cof_ord_le κ).trans_eq (size_of_type hot).symm
    have hinf := aleph0_le_mk_set.mp (hc.le.trans hk)
    have hb : w \ {i} ⊆ Iio j := fun x hx => (hw hx.1).2
    have hsize := (mk_sdiff_eq_left_of_finite hinf (finite_singleton i)).trans
      (size_of_type hot)
    obtain ⟨T,hT,hbig⟩ := h.hit j hj.1.1 _ hb hsize
    have hinc : T ∩ (w \ {i}) ⊆ (T ∩ w) \ Iic i := by
      rintro x ⟨ht,hx,hn⟩
      exact ⟨⟨ht,hx⟩,fun hxi => hn (le_antisymm hxi (hw hx).1)⟩
    obtain ⟨t,ht,hsub,hmeet⟩ := cut_hit (L := Iic i) (w := w) (h.shape j T hT).2
      (fun hxy hy => hxy.trans hy) (hbig.trans (mk_le_mk_of_subset hinc))
    exact ⟨t,mem_rows.mpr ⟨j,le_rfl,T,hT,ht⟩,fun x hx =>
      ⟨lt_of_not_ge (hsub hx).2,(h.shape j T hT).1 (hsub hx).1⟩,hmeet⟩

end InfinitaryCombinatorics.ShelahGuessing
