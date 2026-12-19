import InfinitaryCombinatorics.PCF.CCCLinked
import InfinitaryCombinatorics.Partitions.PairPartition

/-!
# Revised GCH and Knaster families

Shelah, Sh:575, Theorem 8.1(2). No bound on the size of the Boolean
algebra. The indexed form allows repetitions and simultaneous thinning
in a product with fewer coordinates than the strong limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
open scoped Ordinal
universe u
variable {B P I V : Type u} {τ μ L : Cardinal.{u}}

/-- A simultaneous form: a single large subfamily works in every
coordinate, even when its projection is very small. -/
theorem revised_knaster_family {Q : I → Type u} [∀ i, Preorder (Q i)]
    (hcc : ∀ i, CCC (Q i)) (ht : τ.IsStrongLimit) (hu : ℵ₀ < τ)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ) (hi : #I < τ)
    (hv : μ < (#V).ord.cof) (hb : #V ≤ 2 ^ μ) (f : V → ∀ i, Q i) :
    ∃ T : Set V, #T = #V ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ i, Compatible (f x i) (f y i) := by
  choose c hc using fun i => ccc_colour (hcc i) ht hu hm hp
    (X := range (fun v => f v i)) (mk_range_le.trans hb)
  let a (x : V) := fun i => c i (f x i)
  have hs : #(I → Point μ) < (#V).ord.cof := by
    rw [mk_arrow,lift_id,lift_id,Point,mk_ord_toType]
    exact ((le_powerlt μ hi).trans_eq hp).trans_lt hv
  obtain ⟨z,hz⟩ := full_size_fiber a (hm.trans (hv.le.trans (Ordinal.cof_ord_le _))) hs
  refine ⟨_,hz,fun x hx y hy i => hc i _ (mem_range_self x) _ (mem_range_self y) ?_⟩
  exact congrFun ((show a x = z from hx).trans (show a y = z from hy).symm) i

/-- The full product need not be ccc. -/
theorem revised_knaster_product {Q : I → Type u} [∀ i, Preorder (Q i)]
    (hcc : ∀ i, CCC (Q i)) (ht : τ.IsStrongLimit) (hu : ℵ₀ < τ)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ) (hi : #I < τ)
    {X : Set (∀ i, Q i)} (hx : μ < (#X).ord.cof) (hb : #X ≤ 2 ^ μ) :
    ∃ T ⊆ X, #T = #X ∧ Linked T := by
  obtain ⟨A,ha,h⟩ := revised_knaster_family hcc ht hu hm hp hi hx hb Subtype.val
  refine ⟨Subtype.val '' A,image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans ha,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
  choose z hz hk using h x hx y hy
  exact ⟨z,hz,hk⟩

/-- Repetitions are allowed. -/
theorem revised_knaster_indexed [Preorder P] (hcc : CCC P) (ht : τ.IsStrongLimit)
    (hu : ℵ₀ < τ) (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ)
    (hv : μ < (#V).ord.cof) (hb : #V ≤ 2 ^ μ) (f : V → P) :
    ∃ T : Set V, #T = #V ∧ ∀ x ∈ T, ∀ y ∈ T, Compatible (f x) (f y) := by
  obtain ⟨T,hT,h⟩ := revised_knaster_family (Q := fun _ : PUnit.{u+1} => P)
    (fun _ => hcc) ht hu hm hp (by simpa using (one_le_aleph0.trans_lt hu))
    hv hb (fun x _ => f x)
  exact ⟨T,hT,fun x hx y hy => h x hx y hy PUnit.unit⟩

/-- An individual ccc preorder, allowing singular #X of sufficiently
large cofinality. -/
theorem revised_knaster [Preorder P] (hcc : CCC P) (ht : τ.IsStrongLimit)
    (hu : ℵ₀ < τ) (hm : ℵ₀ ≤ μ) (hp : μ ^< τ = μ)
    {X : Set P} (hx : μ < (#X).ord.cof) (hb : #X ≤ 2 ^ μ) :
    ∃ T ⊆ X, #T = #X ∧ Linked T := by
  obtain ⟨A,ha,h⟩ := revised_knaster_indexed hcc ht hu hm hp hx hb Subtype.val
  refine ⟨Subtype.val '' A,image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans ha,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
  exact h x hx y hy

/-- Shelah, Theorem 8.1(2), for positive elements of arbitrary
ccc Boolean algebras. No bound on #B or completeness hypothesis. -/
theorem ccc_knaster [BooleanAlgebra B]
    (hcc : ∀ A : Set B, (∀ x ∈ A, x ≠ ⊥) → A.Pairwise (fun x y => x ⊓ y = ⊥) → A.Countable)
    (hm : ℵ₀ ≤ μ) (hp : μ ^< (ℶ_ ω) = μ) (hr : L.IsRegular)
    (hl : μ < L) (hu : L ≤ 2 ^ μ) {X : Set B} (hx : #X = L) (hn : ∀ x ∈ X, x ≠ ⊥) :
    ∃ T ⊆ X, #T = L ∧ ∀ x ∈ T, ∀ y ∈ T, x ⊓ y ≠ ⊥ := by
  let f : X → {x : B // x ≠ ⊥} := fun x => ⟨_,hn _ x.property⟩
  have hcf : μ < (#X).ord.cof := by rw [hx, hr.cof_ord]; exact hl
  obtain ⟨A,ha,h⟩ := revised_knaster_indexed (positive_ccc hcc)
    (isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit)
    (beth_zero.symm.trans_lt (beth_strictMono Ordinal.omega0_pos)) hm hp hcf
    (hx.trans_le hu) f
  refine ⟨Subtype.val '' A,image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans (ha.trans hx),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨v,hv,hv'⟩ := h x hx y hy
  exact fun e => v.property (bot_unique ((le_inf (show v.val ≤ x.val from hv)
    (show v.val ≤ y.val from hv')).trans_eq e))

end InfinitaryCombinatorics.PCF
