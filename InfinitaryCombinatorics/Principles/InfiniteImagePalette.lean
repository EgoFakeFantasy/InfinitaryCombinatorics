import InfinitaryCombinatorics.Principles.ShelahGuessing.Tables

/-!
# Small families detecting large sets by their images

For regular λ, choose at most κ maps into λ on a domain of size at most
κ. Every test of size at least λ has a full-sized image under one of
the maps. At each stage either an initial segment suffices, or a
cofinal set of size λ supplies a single map for all remaining tests.
-/

namespace InfinitaryCombinatorics
open Set Cardinal ShelahGuessing
universe u

private theorem cofinal_readout (X : Type u) [LinearOrder X] [NoMaxOrder X]
    {I : Type u} (reg : (#I).IsRegular) :
    ∃ f : X → I, ∀ S : Set X, #I ≤ #S → (∀ x, #(S ∩ Iio x : Set X) < #I) →
      #I ≤ #(f '' S) := by
  classical
  by_cases ex : ∃ T : Set X, #T = #I ∧ IsCofinal T
  · obtain ⟨T,size,cof⟩ := ex
    obtain ⟨e⟩ := Cardinal.eq.mp size
    have above (x : X) : ∃ y : T, x < y.val := by
      obtain ⟨z,lt⟩ := exists_gt x
      obtain ⟨y,hy,le⟩ := cof z
      exact ⟨⟨y,hy⟩,lt.trans_le le⟩
    choose g high using above
    refine ⟨e ∘ g,fun S large small => ?_⟩
    rw [Set.image_comp,mk_image_eq e.injective]
    by_contra! few
    have cover : S ⊆ ⋃ y : g '' S, S ∩ Iio y.val.val :=
      fun x hx => mem_iUnion.mpr ⟨⟨g x,mem_image_of_mem _ hx⟩,hx,high x⟩
    exact large.not_gt ((mk_le_mk_of_subset cover).trans_lt
      ((card_iUnion_lt_iff_forall_of_isRegular reg few).mpr fun y => small y.val.val))
  obtain ⟨i⟩ := mk_ne_zero_iff.mp reg.pos.ne'
  refine ⟨fun _ => i,fun S large small => ?_⟩
  obtain ⟨T,sub,size⟩ := le_mk_iff_exists_subset.mp large
  refine (ex ⟨T,size,?_⟩).elim
  by_contra bad
  obtain ⟨x,bound⟩ := not_isCofinal_iff.mp bad
  exact (small x).not_ge (size.ge.trans
    (mk_le_mk_of_subset (subset_inter sub fun y hy => bound y hy)))

/-- The family is chosen before the test set. No regularity or
cofinality restriction is needed on the size of the domain. -/
theorem regular_image_family {X I : Type u} {κ : Cardinal.{u}}
    (reg : (#I).IsRegular) (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) :
    ∃ F : Set (X → I), #F ≤ κ ∧
      ∀ S : Set X, #I ≤ #S → ∃ f ∈ F, #I ≤ #(f '' S) := by
  classical
  suffices ∀ μ : Cardinal.{u}, ∀ Y : Type u, #Y = μ → μ ≤ κ →
      ∃ F : Set (Y → I), #F ≤ κ ∧
        ∀ S : Set Y, #I ≤ #S → ∃ f ∈ F, #I ≤ #(f '' S) from this _ X rfl hx
  intro μ
  induction μ using Cardinal.lt_wf.induction with
  | ind μ ih =>
    intro Y size le
    rcases le_or_gt μ (#I) with small | big
    · obtain ⟨e⟩ : Nonempty (Y ↪ I) := size.trans_le small
      exact ⟨{(e : Y → I)},(mk_singleton _).trans_le (one_lt_aleph0.le.trans hk),
        fun _ large => ⟨e,rfl,large.trans_eq (mk_image_eq e.injective).symm⟩⟩
    obtain ⟨i⟩ := mk_ne_zero_iff.mp reg.pos.ne'
    have segments (x : Point μ) :
        ∃ F : Set (Point μ → I), #F ≤ κ ∧
          ∀ S : Set (Point μ), #I ≤ #(S ∩ Iio x : Set (Point μ)) →
            ∃ f ∈ F, #I ≤ #(f '' S) := by
      have lt := size_below x
      obtain ⟨F,bound,hit⟩ := ih _ lt (Iio x) rfl (lt.le.trans le)
      let extend (f : Iio x → I) (y : Point μ) := if h : y < x then f ⟨y,h⟩ else i
      refine ⟨extend '' F,mk_image_le.trans bound,?_⟩
      intro S large
      let T : Set (Iio x) := Subtype.val ⁻¹' S
      have sub : S ∩ Iio x ⊆ Subtype.val '' T := fun y hy => ⟨⟨y,hy.2⟩,hy.1,rfl⟩
      obtain ⟨f,hf,h⟩ := hit T (large.trans ((mk_le_mk_of_subset sub).trans mk_image_le))
      refine ⟨extend f,mem_image_of_mem _ hf,h.trans (mk_le_mk_of_subset ?_)⟩
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨y.val,hy,?_⟩
      unfold extend
      rw [dite_eq_left (show y.val < x from y.property)]
    choose F bound hit using segments
    let : NoMaxOrder (Point μ) := Cardinal.noMaxOrder (reg.aleph0_le.trans big.le)
    obtain ⟨g,covers⟩ := cofinal_readout (Point μ) reg
    let G := insert g (⋃ x, F x)
    have small : #G ≤ κ := mk_insert_le.trans
      ((add_le_add (ShelahGuessing.union_le hk ((mk_ord_toType _).trans_le le) bound) le_rfl).trans_eq
        (Cardinal.add_one_eq hk))
    obtain ⟨e⟩ : Nonempty (Y ↪ Point μ) := (size.trans (mk_ord_toType μ).symm).le
    refine ⟨(fun f => f ∘ e) '' G,mk_image_le.trans small,?_⟩
    intro S large
    have choose_map : ∃ f ∈ G, #I ≤ #(f '' (e '' S)) := by
      by_cases h : ∀ x, #(e '' S ∩ Iio x : Set (Point μ)) < #I
      · exact ⟨g,mem_insert _ _,covers _ (large.trans_eq (mk_image_eq e.injective).symm) h⟩
      simp only [not_forall,not_lt] at h
      obtain ⟨x,large'⟩ := h
      obtain ⟨f,hf,live⟩ := hit x _ large'
      exact ⟨f,Or.inr (mem_iUnion.mpr ⟨x,hf⟩),live⟩
    obtain ⟨f,hf,live⟩ := choose_map
    refine ⟨f ∘ e,mem_image_of_mem (fun f => f ∘ e) hf,?_⟩
    rw [Set.image_comp]
    exact live

/-- A family of maps to the naturals detects every infinite subset. -/
theorem infinite_image_family {X : Type u} {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) :
    ∃ F : Set (X → ℕ), #F ≤ κ ∧
      ∀ S : Set X, S.Infinite → ∃ f ∈ F, (f '' S).Infinite := by
  let Y := Point (ℵ₀ : Cardinal.{u})
  have size : #Y = ℵ₀ := mk_ord_toType _
  have reg : (#Y).IsRegular := by rw [size]; exact isRegular_aleph0
  let : Countable Y := mk_le_aleph0_iff.mp size.le
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat Y
  obtain ⟨F,small,hit⟩ := regular_image_family reg hk hx
  refine ⟨(fun f => e ∘ f) '' F,mk_image_le.trans small,?_⟩
  intro S inf
  obtain ⟨f,hf,large⟩ := hit S (size.trans_le (aleph0_le_mk_set.mpr inf))
  refine ⟨e ∘ f,mem_image_of_mem (fun f => e ∘ f) hf,?_⟩
  rw [Set.image_comp,infinite_image_iff inj.injOn]
  exact aleph0_le_mk_set.mp (size.ge.trans large)

/-- A palette on the naturals lifts to every domain. Every color is
realized infinitely often on each infinite test by one palette member. -/
theorem countable_palette_transfer {X : Type u} {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) {D : Set (ℕ → ℕ)} (ds : Cardinal.lift.{u} #D ≤ κ)
    (palette : ∀ S : Set ℕ, S.Infinite → ∃ c ∈ D, ∀ i : ℕ, {j ∈ S | c j = i}.Infinite) :
    ∃ C : Set (X → ℕ), #C ≤ κ ∧ ∀ s : Set X, s.Infinite →
      ∃ c ∈ C, ∀ i : ℕ, {x ∈ s | c x = i}.Infinite := by
  obtain ⟨F,small,hit⟩ := infinite_image_family hk hx
  let color (z : F × D) := z.2.val ∘ z.1.val
  have size : #(F × D) ≤ κ := by
    rw [mk_prod, lift_uzero]
    exact Cardinal.mul_le_of_le hk small ds
  refine ⟨range color,mk_range_le.trans size,?_⟩
  intro s hs
  obtain ⟨f,hf,inf⟩ := hit s hs
  obtain ⟨c,hc,many⟩ := palette _ inf
  refine ⟨color (⟨f,hf⟩,⟨c,hc⟩),mem_range_self _,fun i => ?_⟩
  apply Set.Infinite.of_image f
  apply (many i).mono
  rintro _ ⟨⟨x,hx,rfl⟩,hi⟩
  exact ⟨x,⟨hx,hi⟩,rfl⟩

end InfinitaryCombinatorics
