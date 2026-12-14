import InfinitaryCombinatorics.PCF.OrdinalTrichotomy
import InfinitaryCombinatorics.PCF.Profile
import InfinitaryCombinatorics.PCF.SingularScales

/-!
# Uniform exact bounds and local comparison

The interleaving criterion and the obstructions in Lambie-Hanson,
*Good and bad points in scales*, Proposition 5.1 and §7. The ladder
lemmas work for arbitrary ideals on ordinal functions; the goodness
criterion uses the original ordered tails, not a larger ideal.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {J K : Ideal I} {θ : Cardinal.{u}}
  {f : X → I → Ordinal.{u}} {d : Y → I → Ordinal.{u}}
  {g h z : I → Ordinal.{u}}

theorem LtMod.trans (h₁ : LtMod J g h) (h₂ : LtMod J h z) : LtMod J g z :=
  J.eventually_mono (J.eventually_and h₁ h₂) fun _ p => p.1.trans p.2

/-- Uniform over the coordinates where the test is valid, without
requiring the test itself to be below the exact bound. -/
theorem ExactUpper.compare [Nonempty X] (he : ExactUpper J f g) (t : I → Ordinal.{u}) :
    ∃ y, J.Eventually fun i => t i < g i → t i < f y i := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  let p i := if t i < g i then t i else f x i
  have hp : LtMod J p g := by
    apply J.eventually_mono (he.1 x)
    intro i hi
    unfold p
    split <;> assumption
  obtain ⟨y,hy⟩ := he.2 _ hp
  exact ⟨y,J.eventually_mono hy fun i hi h => (if_pos h : p i = t i) ▸ hi⟩

/-- Exactness persists for every larger ideal. -/
theorem ExactUpper.mono [Nonempty X] (he : ExactUpper J f g) (hle : J.Le K) :
    ExactUpper K f g := by
  refine ⟨fun x => hle _ (he.1 x),fun t ht => ?_⟩
  obtain ⟨y,hy⟩ := he.compare t
  exact ⟨y,K.eventually_mono (K.eventually_and ht (hle _ hy)) fun _ h => h.2 h.1⟩

theorem ExactUpper.least [Nonempty X] (he : ExactUpper J f g) : LeastUpper J f g := by
  refine ⟨he.1,fun t ht => ?_⟩
  obtain ⟨y,hy⟩ := he.compare t
  exact J.eventually_mono (J.eventually_and hy (ht y)) fun _ p =>
    le_of_not_gt fun h => p.2.not_ge (p.1 h).le

theorem ExactUpper.unique [Nonempty X] (he : ExactUpper J f g) (he' : ExactUpper J f h) :
    J.Eventually fun i => g i = h i :=
  J.eventually_mono (J.eventually_and (he.least.2 _ he'.1) (he'.least.2 _ he.1))
    fun _ p => le_antisymm p.1 p.2

theorem ExactUpper.congr (he : ExactUpper J f g) (hh : J.Eventually fun i => g i = h i) :
    ExactUpper J f h :=
  ⟨fun x => J.eventually_mono (J.eventually_and (he.1 x) hh) fun _ p => p.1.trans_eq p.2,
    fun t ht => he.2 t (J.eventually_mono (J.eventually_and ht hh)
      fun _ p => p.1.trans_eq p.2.symm)⟩

/-- Each coordinate has a strictly increasing ladder of the same
length. The strict cofinality clause permits exact comparison. -/
structure UniformLadder (g : I → Ordinal.{u}) (q : Point θ → I → Ordinal.{u}) : Prop where
  increasing : ∀ i, StrictMono fun x => q x i
  below : ∀ x i, q x i < g i
  cofinal : ∀ i ξ, ξ < g i → ∃ x, ξ < q x i

variable {q : Point θ → I → Ordinal.{u}}

theorem uniform_ladder (ht : θ.IsRegular) (hc : ∀ i, (g i).cof = θ) :
    ∃ q : Point θ → I → Ordinal.{u}, UniformLadder g q := by
  choose e hem hec using fun i =>
    fundamental (κ := θ) (T := (g i).ToType) ((hc i).symm.trans (Ordinal.cof_toType _).symm)
  let p (x : Point θ) (i) := (Ordinal.ToType.mk.symm (e i x)).val
  have hp (i) : StrictMono (fun x => p x i) :=
    fun _ _ hxy => Ordinal.ToType.mk.symm.strictMono (hem i hxy)
  refine ⟨p,hp,fun x i => (Ordinal.ToType.mk.symm (e i x)).property,fun i ξ hξ => ?_⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hec i (Ordinal.ToType.mk ⟨ξ,hξ⟩)
  have hle := Ordinal.ToType.mk.symm.monotone hx
  rw [OrderIso.symm_apply_apply] at hle
  letI := Cardinal.noMaxOrder ht.aleph0_le
  obtain ⟨y,hy⟩ := exists_gt x
  exact ⟨y,(show ξ ≤ p x i from hle).trans_lt (hp i hy)⟩

theorem ExactUpper.congr_family {f' : X → I → Ordinal.{u}} (he : ExactUpper J f g)
    (hh : ∀ x, J.Eventually fun i => f x i = f' x i) : ExactUpper J f' g := by
  refine ⟨fun x => J.eventually_mono (J.eventually_and (hh x) (he.1 x))
    fun _ p => p.1.symm.trans_lt p.2,fun t ht => ?_⟩
  obtain ⟨x,hx⟩ := he.2 t ht
  exact ⟨x,J.eventually_mono (J.eventually_and hx (hh x)) fun _ p => p.1.trans_eq p.2⟩

/-- Every test below the bound is below a *single* step on all
its valid coordinates. This gives Lambie-Hanson 7.2 by contraposition. -/
theorem UniformLadder.bound (hq : UniformLadder g q) (ht : θ.IsRegular)
    (hi : #I < θ) (z : I → Ordinal.{u}) :
    ∃ x, ∀ i, z i < g i → z i < q x i := by
  letI := point_nonempty ht
  have step (i) : ∃ x, z i < g i → z i < q x i := by
    by_cases h : z i < g i
    · obtain ⟨x,hx⟩ := hq.cofinal i _ h
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary _,fun hi => (h hi).elim⟩
  choose p hp using step
  obtain ⟨x,hx⟩ := strict_bound ht hi p
  exact ⟨x,fun i h => (hp i h).trans (hq.increasing i (hx i))⟩

theorem UniformLadder.exact (hq : UniformLadder g q) (ht : θ.IsRegular)
    (hi : #I < θ) (J : Ideal I) : ExactUpper J q g := by
  refine ⟨fun x => J.eventually_of_forall (hq.below x),fun z hz => ?_⟩
  obtain ⟨x,hx⟩ := hq.bound ht hi z
  exact ⟨x,J.eventually_mono hz hx⟩

/-- Lambie-Hanson 7.2 and its converse. The same test function is used
on both sides, even if it is not a row of the original sequence. -/
theorem UniformLadder.escapes_iff (hq : UniformLadder g q) (ht : θ.IsRegular)
    (hi : #I < θ) (J : Ideal I) (z : I → Ordinal.{u}) :
    (∀ y, ¬ LtMod J z (q y)) ↔ ¬ LtMod J z g := by
  constructor
  · intro h hz
    obtain ⟨x,hx⟩ := (hq.exact ht hi J).2 z hz
    exact h x hx
  exact fun h y hy => h (hy.trans ((hq.exact ht hi J).1 y))

/-- The two interleaving requirements are strict modulo the same ideal. -/
def Interleaved (J : Ideal I) (f : X → I → Ordinal.{u}) (d : Y → I → Ordinal.{u}) :=
  (∀ x, ∃ y, LtMod J (f x) (d y)) ∧ ∀ y, ∃ x, LtMod J (d y) (f x)

theorem ExactUpper.iff_interleaved (he : ExactUpper J d g) :
    ExactUpper J f g ↔ Interleaved J f d := by
  constructor
  · intro h
    exact ⟨fun x => he.2 _ (h.1 x),fun y => h.2 _ (he.1 y)⟩
  rintro ⟨h₁,h₂⟩
  constructor
  · intro x
    obtain ⟨y,hy⟩ := h₁ x
    exact hy.trans (he.1 y)
  intro t ht
  obtain ⟨y,hy⟩ := he.2 _ ht
  obtain ⟨x,hx⟩ := h₂ y
  exact ⟨x,hy.trans hx⟩

/-- The two possible failures: some row is not below the bound,
or some rung of the ladder escapes every row. -/
theorem UniformLadder.obstructions (hq : UniformLadder g q) (ht : θ.IsRegular)
    (hi : #I < θ) : ¬ ExactUpper J f g ↔
      (∃ x, ¬ LtMod J (f x) g) ∨ ∃ y, ∀ x, ¬ LtMod J (q y) (f x) := by
  constructor
  · intro hn
    by_cases h : Upper J f g
    · right
      by_contra! hh
      have he := hq.exact ht hi J
      exact hn (he.iff_interleaved.mpr ⟨fun x => he.2 _ (h x),hh⟩)
    exact Or.inl (not_forall.mp h)
  rintro (⟨x,hx⟩ | ⟨y,hy⟩) he
  · exact hx (he.1 x)
  obtain ⟨x,hx⟩ := he.2 (q y) (J.eventually_of_forall (hq.below y))
  exact hy x hx

/-- The actual pointwise supremum, with no coordinatewise ceiling assumed. -/
theorem ladder_of_strictMono (ht : θ.IsRegular) (hm : ∀ i, StrictMono (fun x => q x i)) :
    UniformLadder (fun i => ⨆ x, q x i) q ∧ ∀ i, (⨆ x, q x i).cof = θ := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  refine ⟨⟨hm,?_,fun _ _ h => Ordinal.lt_iSup_iff.mp h⟩,fun i => ?_⟩
  · intro x i
    obtain ⟨y,hy⟩ := exists_gt x
    exact (hm i hy).trans_le (Ordinal.le_iSup (fun z => q z i) y)
  exact (Ordinal.cof_iSup (hm i)).trans ((Ordinal.cof_toType _).trans ht.cof_ord)

/-- Parts (2) ↔ (3) of Proposition 5.1, for arbitrary ideals. -/
theorem uniform_exact_iff_interleaved (ht : θ.IsRegular) (hi : #I < θ) :
    (∃ g, ExactUpper J f g ∧ ∀ i, (g i).cof = θ) ↔
      ∃ q : Point θ → I → Ordinal.{u}, (∀ i, StrictMono (fun x => q x i)) ∧
        Interleaved J f q := by
  constructor
  · rintro ⟨g,he,hc⟩
    obtain ⟨q,hq⟩ := uniform_ladder ht hc
    exact ⟨q,hq.increasing,(hq.exact ht hi J).iff_interleaved.mp he⟩
  rintro ⟨q,hm,hf⟩
  obtain ⟨hq,hc⟩ := ladder_of_strictMono ht hm
  exact ⟨_,(hq.exact ht hi J).iff_interleaved.mpr hf,hc⟩

end OrdinalProduct

open Cardinal Set OrdinalProduct
universe u
variable {I X : Type u} {a : I → Cardinal.{u}}
  {F : X → Section a}

/-- Read the ordinals of the *given* sections, without a change of factors. -/
noncomputable def ordinalRows (F : X → Section a) (x : X) (i : I) :=
  (Ordinal.ToType.mk.symm (F x i)).val

theorem ordinalRows_lt_iff {x y : X} {i : I} :
    ordinalRows F x i < ordinalRows F y i ↔ F x i < F y i :=
  Ordinal.ToType.mk.symm.lt_iff_lt

variable [LinearOrder I] [LinearOrder X] [Nonempty I] [NoMaxOrder X] [WellFoundedLT X]

/-- A common tail of strict increase gives a ladder on every
coordinate, filling only the bounded initial segment by a dummy ladder. -/
theorem Good.interleaved (hg : Good F) (hf : PCF.Increasing F) :
    ∃ q : Point (Order.cof X) → I → Ordinal.{u}, (∀ i, StrictMono (fun x => q x i)) ∧
      Interleaved (SetIdeal.ofFilter Filter.atTop) (ordinalRows F) q := by
  obtain ⟨S,hs,k,hk⟩ := hg
  have he : Order.cof S = Order.cof X := Order.cof_congr_of_strictMono
    (f := Subtype.val) (fun _ _ h => h) (by simpa using hs)
  obtain ⟨e,hem,hec⟩ := fundamental he.symm
  let q (x : Point (Order.cof X)) (i : I) :=
    if k ≤ i then ordinalRows F (e x).val i else (Ordinal.ToType.mk.symm x).val
  refine ⟨q,?_,?_,?_⟩
  · intro i x y h
    change q x i < q y i
    by_cases hi : k ≤ i
    · simpa only [q,if_pos hi,ordinalRows_lt_iff] using
        hk _ (e x).property _ (e y).property (hem h) i hi
    simpa only [q,if_neg hi] using
      (show (Ordinal.ToType.mk.symm x).val < (Ordinal.ToType.mk.symm y).val from
        Ordinal.ToType.mk.symm.strictMono h)
  · intro x
    obtain ⟨t,ht⟩ := exists_gt x
    obtain ⟨s,hS,hts⟩ := hs t
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := hec ⟨s,hS⟩
    obtain ⟨j,hj⟩ := hf (ht.trans_le (hts.trans hy))
    refine ⟨y,tail_eventually_iff.mpr ⟨max k j,fun i hi => ?_⟩⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
    simpa only [q,if_pos h₁,ordinalRows_lt_iff] using hj i h₂
  intro x
  obtain ⟨y,hy⟩ := exists_gt (e x).val
  obtain ⟨j,hj⟩ := hf hy
  refine ⟨y,tail_eventually_iff.mpr ⟨max k j,fun i hi => ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  simpa only [q,if_pos h₁,ordinalRows_lt_iff] using hj i h₂

variable [Nonempty X]

/-- Thin the ladder intervals, rather than a family of pairwise tail
bounds. The interval witnesses give a single tail for the whole subscale. -/
theorem good_iff_interleaved (hf : PCF.Increasing F) (hi : #I < Order.cof X) :
    Good F ↔ ∃ q : Point (Order.cof X) → I → Ordinal.{u}, (∀ i, StrictMono (fun x => q x i)) ∧
      Interleaved (SetIdeal.ofFilter Filter.atTop) (ordinalRows F) q := by
  refine ⟨fun hg => hg.interleaved hf,?_⟩
  rintro ⟨q,hm,h₁,h₂⟩
  let T := Point (Order.cof X)
  have ht : Order.cof T = Order.cof X := (Ordinal.cof_toType _).trans (Order.cof_ord_cof _)
  letI : NoMaxOrder T := Cardinal.noMaxOrder Order.aleph0_le_cof
  let P (x y : T) (i : I) := ∃ z, ∀ j ≥ i,
    q x j < ordinalRows F z j ∧ ordinalRows F z j < q y j
  have step (x : T) (_ : x ∈ (univ : Set T)) : ∃ y ≥ x, ∃ i, P x y i := by
    obtain ⟨z,hz⟩ := h₂ x
    obtain ⟨y,hy⟩ := h₁ z
    obtain ⟨i,h⟩ := tail_eventually_iff.mp
      ((SetIdeal.ofFilter Filter.atTop).eventually_and hz hy)
    exact ⟨y,((hm i).lt_iff_lt.mp ((h i le_rfl).1.trans (h i le_rfl).2)).le,i,z,h⟩
  obtain ⟨B,hB,k,hk⟩ := separated_tail (hi.trans_eq ht.symm) (fun x => ⟨x,mem_univ x,le_rfl⟩) P step
  choose x _ hx hsep using fun y : B => hk y.val y.property
  choose z hz using hx
  have hl {b c : B} (h : b < c) (j : I) (hj : k ≤ j) : F (z b) j < F (z c) j :=
    ordinalRows_lt_iff.mp (((hz b j hj).2.trans (hm j (hsep c _ b.property h))).trans
      (hz c j hj).1)
  have hmono : StrictMono z := by
    intro b c h
    rcases lt_trichotomy (z b) (z c) with t | t | t
    · exact t
    · exact ((hl h k le_rfl).ne (congrArg (fun a => F a k) t)).elim
    obtain ⟨i,hi⟩ := hf t
    exact ((hl h (max k i) (le_max_left _ _)).not_ge (hi _ (le_max_right _ _)).le).elim
  refine ⟨range z,?_,k,?_⟩
  · intro t
    obtain ⟨y,hy⟩ := h₁ t
    obtain ⟨i,hi⟩ := tail_eventually_iff.mp hy
    obtain ⟨b,hb,hyb⟩ := hB y
    obtain ⟨u,hu⟩ := exists_gt b
    obtain ⟨c,hc,huc⟩ := hB u
    let w : B := ⟨c,hc⟩
    have hlt := hyb.trans_lt (hsep w b hb (hu.trans_le huc))
    refine ⟨z w,mem_range_self w,le_of_not_gt fun h => ?_⟩
    obtain ⟨l,hl⟩ := hf h
    let j := max (max k i) l
    have p := (hi j ((le_max_right _ _).trans (le_max_left _ _))).trans
      ((hm j hlt).trans (hz w j ((le_max_left _ _).trans (le_max_left _ _))).1)
    exact (ordinalRows_lt_iff.mp p).not_ge (hl j (le_max_right _ _)).le
  rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ h
  exact hl (hmono.lt_iff_lt.mp h)

/-- Lambie-Hanson, Proposition 5.1. Apply this to the restriction to
`Iio β`. The common cofinality holds at **every** coordinate. -/
theorem good_iff_uniform_exact (hf : PCF.Increasing F) (hi : #I < Order.cof X) :
    Good F ↔ ∃ g, ExactUpper (SetIdeal.ofFilter Filter.atTop) (ordinalRows F) g ∧
      ∀ i, (g i).cof = Order.cof X :=
  (good_iff_interleaved hf hi).trans
    (uniform_exact_iff_interleaved ⟨Order.aleph0_le_cof,(Order.cof_ord_cof X).ge⟩ hi).symm

end InfinitaryCombinatorics.PCF
