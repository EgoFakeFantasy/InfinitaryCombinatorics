import InfinitaryCombinatorics.PCF.TimedApproachability

/-!
# Bounded graphs of short cofinal maps

A single pool of graphs can be indexed before any cofinal map is
specified. The size bound concerns only graphs in the pool whose two
coordinates are bounded by the same point. The pool need not contain
any sets other than the desired prefixes.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
universe u
variable {ν : Cardinal.{u}} {F : Set (Set (Point ν × Point ν))}

/-- All proper prefixes of one short cofinal map occur in F.
No index or timing requirement is imposed on these occurrences. -/
def HasPrefixGraphs (F : Set (Set (Point ν × Point ν))) (γ : Point ν) : Prop :=
  ∃ ζ < γ, ∃ e : Iio ζ → Iio γ, Monotone e ∧ IsCofinal (range e) ∧
    ∀ y : Iio ζ, ((fun p : Iio ζ => (p.val,(e p).val)) '' Iio y) ∈ F

/-- The same list and club work for all short lengths. Even on a graph
with extraneous pairs, retain only values unique at their position. -/
theorem early_of_prefix_graphs (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    (size : ∀ α : Point ν, #{G ∈ F | G ⊆ Iic α ×ˢ Iic α} < ν) :
    ∃ (E : Point ν → Point ν → Set (Point ν)) (C : Set (Point ν)),
      (∀ ξ p, (E ξ p).Subsingleton) ∧ IsClub C ∧
      ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) → HasPrefixGraphs F γ → EarlyApproximation E γ := by
  let B (α : Point ν) := {G ∈ F | G ⊆ Iic α ×ˢ Iic α}
  let T := ⋃ α, B α
  have small : #T ≤ ν :=
    union_size hu.le (mk_ord_toType _).le (fun α => (size α).le)
  obtain ⟨index⟩ : Nonempty (T ↪ Point ν) := small.trans_eq (mk_ord_toType _).symm
  let code (α : Point ν) (G : B α) : Point ν :=
    index ⟨G.val,mem_iUnion.mpr ⟨α,G.property⟩⟩
  let E (ξ p : Point ν) := {x | ∃ G : T, index G = ξ ∧
    (p,x) ∈ G.val ∧ ∀ y, (p,y) ∈ G.val → y = x}
  have unique (ξ p) : (E ξ p).Subsingleton := by
    rintro x ⟨G,hG,_,only⟩ y ⟨H,hH,hy,_⟩
    have eq := index.injective (hH.trans hG.symm)
    rw [eq] at hy
    exact (only y hy).symm
  obtain ⟨C,hC,early⟩ := ShelahGuessing.closure_club reg hu (fun α => range (code α))
    (fun α => mk_range_le.trans_lt (size α))
  refine ⟨E,C,unique,hC,?_⟩
  rintro γ hγ high ⟨ζ,lt,e,mono,cof,prefixes⟩
  have le : Order.cof (Iio γ) ≤ Order.cof (Iio ζ) := by
    apply Order.le_cof_iff.mpr
    intro s hs
    have co : IsCofinal (e '' s) := by
      intro z
      obtain ⟨_,⟨p,rfl⟩,zp⟩ := cof z
      obtain ⟨q,hq,pq⟩ := hs p
      exact ⟨_,mem_image_of_mem e hq,zp.trans (mono pq)⟩
    exact (Order.cof_le co).trans mk_image_le
  refine early_of_bounded_prefixes lt e cof (high.trans_le le) ?_
  intro y
  let α := max ζ (e y).val
  have below : α < γ := max_lt lt (e y).property
  let G := (fun p : Iio ζ => (p.val,(e p).val)) '' Iio y
  have mem : G ∈ B α := by
    refine ⟨prefixes y,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have le' : (e p).val ≤ (e y).val := mono (mem_Iio.mp hp).le
    exact ⟨(mem_Iio.mp p.property).le.trans (le_max_left _ _),le'.trans (le_max_right _ _)⟩
  let b : B α := ⟨G,mem⟩
  refine ⟨code α b,early γ hγ α below (mem_range_self b),?_⟩
  intro p hp
  refine ⟨⟨G,mem_iUnion.mpr ⟨α,mem⟩⟩,rfl,⟨p,hp,rfl⟩,?_⟩
  rintro v ⟨q,_,eq⟩
  have same : q = p := Subtype.ext (congrArg Prod.fst eq)
  subst q
  exact (congrArg Prod.snd eq).symm

variable (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
  (quiet : ∀ L < ν, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))

include reg lim high quiet

theorem TimedG.of_prefix_graphs
    (size : ∀ α : Point ν, #{G ∈ F | G ⊆ Iic α ×ˢ Iic α} < ν)
    {B : Set (Point ν)} (club : IsClub B)
    (rows : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ → HasPrefixGraphs F γ) :
    TimedG ν := by
  have hu := aleph0_lt_aleph_one.trans high
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg hu
  obtain ⟨E,C,unique,hC,read⟩ := early_of_prefix_graphs reg hu size
  have width (ξ p) : #(E ξ p) ≤ ℵ₁ :=
    (mk_le_one_iff_set_subsingleton.mpr (unique ξ p)).trans
      (one_lt_aleph0.trans aleph0_lt_aleph_one).le
  exact TimedG.of_early reg lim high quiet width (hC.inter hn club)
    (fun γ hγ cf => read γ hγ.1 (aleph0_lt_aleph_one.trans_eq cf.symm) (rows γ hγ.2 cf))

/-- In particular a failure yields a stationary obstruction for each
fixed pool. Its members need not have been enumerated in advance. -/
theorem stationary_no_prefix_graphs (fail : ¬ TimedG ν)
    (size : ∀ α : Point ν, #{G ∈ F | G ⊆ Iic α ×ˢ Iic α} < ν) :
    IsStationary {γ : Point ν | Order.cof (Iio γ) = ℵ₁ ∧ ¬ HasPrefixGraphs F γ} := by
  by_contra bad
  obtain ⟨B,hB,disj⟩ := not_isStationary_iff.mp bad
  apply fail
  refine TimedG.of_prefix_graphs reg lim high quiet size hB ?_
  intro γ hγ cf
  by_contra miss
  exact Set.disjoint_left.mp disj ⟨cf,miss⟩ hγ

end InfinitaryCombinatorics.PCF
