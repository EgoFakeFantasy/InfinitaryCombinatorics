import InfinitaryCombinatorics.PCF.RevisedKnaster

/-!
# Higher chain conditions and the Knaster property

Shelah, Sh:575, Main Conclusion 8.6. We use the single-cutoff
density result below large cofinality, with thresholds above κ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
universe u
variable {B : Type u} {κ τ μ : Cardinal.{u}}

/-- The first strong limit strictly above κ, for κ infinite. -/
noncomputable def bethOmegaAbove (κ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ n : ℕ, (fun a : Cardinal.{u} => 2 ^ a)^[n] κ

theorem iterate_power_lt_bethOmegaAbove (κ : Cardinal.{u}) (n : ℕ) :
    (fun a : Cardinal.{u} => 2 ^ a)^[n] κ < bethOmegaAbove κ := by
  let f : Cardinal.{u} → Cardinal.{u} := fun a => 2 ^ a
  have h : f^[n+1] κ ≤ bethOmegaAbove κ :=
    le_ciSup Cardinal.bddAbove_of_small (n+1)
  rw [Function.iterate_succ_apply'] at h
  exact (cantor _).trans_le h

theorem lt_bethOmegaAbove (κ : Cardinal.{u}) : κ < bethOmegaAbove κ :=
  iterate_power_lt_bethOmegaAbove κ 0

theorem strongLimit_bethOmegaAbove (κ : Cardinal.{u}) : (bethOmegaAbove κ).IsStrongLimit := by
  refine ⟨((show 0 ≤ κ from zero_le).trans_lt (lt_bethOmegaAbove κ)).ne',fun {ρ} hρ => ?_⟩
  let f : Cardinal.{u} → Cardinal.{u} := fun a => 2 ^ a
  have hex : ∃ n : ℕ, ρ < f^[n] κ := by
    by_contra! hn
    exact hρ.not_ge (ciSup_le hn)
  obtain ⟨n,hn⟩ := hex
  have h := iterate_power_lt_bethOmegaAbove κ (n+1)
  rw [Function.iterate_succ_apply'] at h
  exact (power_le_power_left (by simp) hn.le).trans_lt h

theorem bethOmegaAbove_le (ht : τ.IsStrongLimit) (hk : κ < τ) : bethOmegaAbove κ ≤ τ := by
  apply ciSup_le
  intro n
  suffices (fun a : Cardinal.{u} => 2 ^ a)^[n] κ < τ from this.le
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ht.isStrongPrelimit ih

/-- Completion retains the cardinal chain bound on disjoint
positive elements, without a regularity assumption. -/
theorem positive_completion_cc [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ) :
    ChainCondition κ (Completion {x : B // x ≠ ⊥}) := by
  intro A pos dis
  choose f hf using fun a : A => show ∃ p, cone p ≤ a.val from by
    obtain ⟨_,⟨p,rfl⟩,h⟩ := cone_dense.2 a.val (pos _ a.property)
    exact ⟨p,h⟩
  let g : A → B := fun a => (f a).val
  have hd (a b : A) (hab : a ≠ b) : g a ⊓ g b = ⊥ := by
    by_contra hn
    have h := cone_compat.mpr (show Compatible (f a) (f b) from
      ⟨⟨_,hn⟩,inf_le_left,inf_le_right⟩)
    exact h (bot_unique ((inf_le_inf (hf a) (hf b)).trans_eq
      (dis a.property b.property (fun e => hab (Subtype.ext e)))))
  have hg : Function.Injective g := by
    intro a b h
    by_contra n
    have e := hd a b n
    rw [h,inf_idem] at e
    exact (f b).property e
  have he : #(range g) = #A := by simpa only [lift_id] using mk_range_eq_of_injective hg
  rw [← he]
  apply hcc _ (forall_mem_range.mpr (fun b => (f b).property))
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ n
  exact hd a b (fun e => n (congrArg g e))

/-- A colouring for an arbitrary small subset of a κ-cc Boolean algebra. -/
theorem chain_linked_on [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : κ < τ) (ht : τ.IsStrongLimit) (hu : ℵ₀ < τ)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ) {X : Set B} (hx : #X ≤ 2 ^ μ) :
    LinkedOn X μ := by
  let Y := {x : B // x ∈ X ∧ x ≠ ⊥}
  let p : Y → {x : B // x ≠ ⊥} := fun x => ⟨x.val,x.property.2⟩
  have hY : #Y ≤ #X :=
    mk_le_mk_of_subset (show {x ∈ X | x ≠ ⊥} ⊆ X from fun _ h => h.1)
  let f := cone ∘ p
  obtain ⟨c,hc⟩ := linked_with_chain (positive_completion_cc hcc) hk ht hu hm hp
    (S := range f) (mk_range_le.trans (hY.trans hx))
  refine linked_of_colour hm (c ∘ f) (fun x y h => ?_)
  obtain ⟨z,hz,hz'⟩ := cone_compat.mp
    (hc _ (mem_range_self x) (cone_pos _) _ (mem_range_self y) (cone_pos _) h)
  exact fun e => z.property (bot_unique ((le_inf (show z.val ≤ x.val from hz)
    (show z.val ≤ y.val from hz')).trans_eq e))

/-- Shelah Sh:575, 8.6(1), with the weaker strict power closure.
Neither regularity of κ nor completeness of B is needed. -/
theorem chain_linked [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (hp : μ ^< bethOmegaAbove κ = μ) (hb : #B ≤ 2 ^ μ) :
    LinkedOn (univ : Set B) μ :=
  chain_linked_on hcc (lt_bethOmegaAbove κ) (strongLimit_bethOmegaAbove _)
    (hk.trans_lt (lt_bethOmegaAbove κ)) hm hp (mk_univ.trans_le hb)

/-- Shelah Sh:575, 8.6(2). The cardinality bound is on X only.
It suffices to require high cofinality rather than regularity. -/
theorem chain_knaster [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (hp : μ ^< bethOmegaAbove κ = μ)
    {X : Set B} (hl : μ < (#X).ord.cof) (hu : #X ≤ 2 ^ μ) (hn : ∀ x ∈ X, x ≠ ⊥) :
    ∃ T ⊆ X, #T = #X ∧ ∀ x ∈ T, ∀ y ∈ T, x ⊓ y ≠ ⊥ := by
  obtain ⟨c,hc⟩ := chain_linked_on hcc (lt_bethOmegaAbove κ) (strongLimit_bethOmegaAbove _)
    (hk.trans_lt (lt_bethOmegaAbove κ)) hm hp hu
  obtain ⟨z,hz⟩ := full_size_fiber (fun x : X => c x.val)
    (hm.trans (hl.le.trans (Ordinal.cof_ord_le _))) ((mk_ord_toType _).trans_lt hl)
  let A := (fun x : X => c x.val) ⁻¹' {z}
  refine ⟨Subtype.val '' A,image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans hz,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact hc _ x.property (hn _ x.property) _ y.property (hn _ y.property)
    ((show c x.val = z from hx).trans (show c y.val = z from hy).symm)

/-- Both clauses under the original full-power hypothesis of 8.6. -/
theorem chain_consequences [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → #A < κ)
    (hk : ℵ₀ ≤ κ) (hm : ℵ₀ ≤ μ) (hp : μ ^ bethOmegaAbove κ = μ) :
    (#B ≤ 2 ^ μ → LinkedOn (univ : Set B) μ) ∧
    ∀ L : Cardinal.{u}, L.IsRegular → μ < L → L ≤ 2 ^ μ →
      ∀ X : Set B, #X = L → (∀ x ∈ X, x ≠ ⊥) →
        ∃ T ⊆ X, #T = L ∧ ∀ x ∈ T, ∀ y ∈ T, x ⊓ y ≠ ⊥ := by
  have he : μ ^< bethOmegaAbove κ = μ := by
    apply le_antisymm
    · exact powerlt_le.mpr fun _ h =>
        (power_le_power_left (aleph0_pos.trans_le hm).ne' h.le).trans_eq hp
    · exact (power_one μ).symm.trans_le (le_powerlt μ
        ((one_le_aleph0.trans hk).trans_lt (lt_bethOmegaAbove κ)))
  refine ⟨chain_linked hcc hk hm he,fun L hr hl hu X hx hn => ?_⟩
  have h := chain_knaster hcc hk hm he (by rw [hx,hr.cof_ord]; exact hl) (hx.trans_le hu) hn
  rwa [hx] at h

end InfinitaryCombinatorics.PCF
