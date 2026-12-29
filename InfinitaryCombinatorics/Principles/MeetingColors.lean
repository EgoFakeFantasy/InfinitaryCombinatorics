import InfinitaryCombinatorics.Principles.ShelahGuessing.Meeting

/-! # Countably many colors from small meeting families -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal
universe u

/-- Pull a palette on the naturals back along an injection on each meeting
table. One coloring then realizes all colors infinitely often on the target. -/
theorem H.countable_colors {X : Type u} {θ κ : Cardinal.{u}} (h : H θ κ)
    (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) {D : Set (ℕ → ℕ)} (ds : Cardinal.lift.{u} #D ≤ κ)
    (palette : ∀ S : Set ℕ, S.Infinite → ∃ c ∈ D, ∀ i : ℕ, {j ∈ S | c j = i}.Infinite) :
    ∃ C : Set (X → ℕ), #C ≤ κ ∧ ∀ s : Set X, θ ≤ #s →
      ∃ c ∈ C, ∀ i : ℕ, {x ∈ s | c x = i}.Infinite := by
  obtain ⟨F,hf,meet⟩ := h.on_set (univ : Set X) (mk_univ.trans_le hx)
  have codes : ∀ t : F, ∃ e : X → ℕ, InjOn e t.val := fun t =>
    countable_iff_exists_injOn.mp (le_aleph0_iff_set_countable.mp (meet.shape _ t.property).2)
  choose e inj using codes
  let color : F × D → X → ℕ := fun z x => z.2.val (e z.1 x)
  have size : #(F × D) ≤ κ := by
    rw [mk_prod, lift_uzero]
    exact (mul_le_mul' hf ds).trans_eq (mul_eq_self hk)
  refine ⟨range color,mk_range_le.trans size,?_⟩
  intro s hs
  obtain ⟨t,ht,hit⟩ := meet.hit s (subset_univ s) hs
  let a : F := ⟨t,ht⟩
  have inf : (e a '' (t ∩ s)).Infinite :=
    (infinite_image_iff ((inj a).mono inter_subset_left)).mpr (aleph0_le_mk_set.mp hit)
  obtain ⟨c,hc,many⟩ := palette _ inf
  refine ⟨color (a,⟨c,hc⟩),mem_range_self _,?_⟩
  intro i
  apply Set.Infinite.of_image (e a)
  apply (many i).mono
  rintro _ ⟨⟨x,hx,rfl⟩,hi⟩
  exact ⟨x,⟨hx.2,hi⟩,rfl⟩

end InfinitaryCombinatorics.ShelahGuessing
