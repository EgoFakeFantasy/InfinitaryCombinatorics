import InfinitaryCombinatorics.MAD.Neighbour
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The closed core of simultaneous hit witnesses

Castro and Guzmán, *How many analytic sets are needed to form a MAD family?*,
Lemma 13 and Subclaims 16–17. We use the closure of the actual parameter
witnesses instead of the body of a pruned tree. Nodes are replaced by a
countable base of open sets; no well-foundedness is assumed.
-/

namespace InfinitaryCombinatorics.MADTheory.Neighbour
open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]
variable {f : X → ℕ → Bool} {e : ℕ → ℕ → ℕ} {x y : Set ℕ}

/-- All infinite subbranches have the same open hit tests. -/
def UniformHits (e : ℕ → ℕ → ℕ) (f : X → ℕ → Bool) (x : Set ℕ) : Prop :=
  ∀ U : Set X, IsOpen U →
    ∀ y ⊆ x, y.Infinite → ∀ z ⊆ x, z.Infinite → y ∈ Hit e f U → z ∈ Hit e f U

omit [TopologicalSpace X] [PolishSpace X] in
private theorem hit_drop_iff {U : Set X} {i : ℕ} :
    x \ Iic i ∈ Hit e f U ↔ x ∈ Hit e f U := by
  have hm : AlmostSubset x (x \ Iic i) := (finite_Iic i).subset (fun _ hk =>
    Classical.byContradiction fun hn => hk.2 ⟨hk.1,hn⟩)
  have hn := almostSubset_of_subset (show x \ Iic i ⊆ x from diff_subset)
  exact ⟨fun ⟨b,hb,hi⟩ => ⟨b,hb,hit_transfer hn hm hi⟩,
    fun ⟨b,hb,hi⟩ => ⟨b,hb,hit_transfer hm hn hi⟩⟩

/-- Subclaim 16, using positive fusion for Fin and invariance under finite changes. -/
theorem uniform_thinning (e : ℕ → ℕ → ℕ) (hf : Continuous f) (hx : x.Infinite) :
    ∃ y ⊆ x, y.Infinite ∧ UniformHits e f y := by
  obtain ⟨B,hc,_,hB⟩ := exists_countable_basis X
  obtain ⟨V,hV⟩ := (hc.insert univ).exists_eq_range (insert_nonempty _ _)
  have ho (n) : IsOpen (V n) := by
    have hm : V n ∈ insert univ B := hV.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hm with he | he
    · rw [he]; exact isOpen_univ
    · exact hB.isOpen he
  have hr (n) := SetIdeal.finite_happy.analytic_ramsey (E := Hit e f (V n))
    (hit_analytic hf (ho n) e)
  obtain ⟨w,hw,hp,hd⟩ := SetIdeal.finite_happy.fusion (x := x) hx
    (fun _ n => (hr n).dense ∅)
  have hi : w.Infinite := hp
  refine ⟨w,hw,hi,?_⟩
  intro U hu y hy hy' z hz hz'
  rintro ⟨b,hb,hb'⟩
  obtain ⟨W,hW,hbW,hsub⟩ := hB.exists_subset_of_mem_open hb hu
  obtain ⟨n,rfl⟩ := (show W ∈ range V by rw [← hV]; exact mem_insert_of_mem _ hW)
  obtain ⟨i,hi',hni⟩ := hi.exists_gt n
  have hs : (↑({i} : Finset ℕ) : Set ℕ) ⊆ w := by simpa using hi'
  have hh := hd {i} hs n (by simpa using hni.le)
  simp only [SetIdeal.Decides,SetIdeal.Forces,Finset.coe_empty,empty_union] at hh
  have sub (u : Set ℕ) (h : u ⊆ w) : u \ Iic i ⊆ SetIdeal.after w {i} := by
    intro j hj
    exact ⟨h hj.1,fun k hk => (Finset.mem_singleton.mp hk).symm ▸ lt_of_not_ge hj.2⟩
  have hm : y ∈ Hit e f (V n) := ⟨b,hbW,hb'⟩
  have hYes := hh.resolve_right fun hn =>
    hn _ (sub y hy) (hy'.diff (finite_Iic i)) (hit_drop_iff.mpr hm)
  obtain ⟨b',hbV,hb''⟩ := hit_drop_iff.mp (hYes _ (sub z hz) (hz'.diff (finite_Iic i)))
  exact ⟨b',hsub hbV,hb''⟩

/-- The two-open-set separation lemma (Törnquist, as in Castro–Guzmán,
Lemma 13). The one bound works for all pairs of parameters from the two sets. -/
theorem separated (hf : Continuous f)
    (had : ∀ a b, f a ≠ f b → (output f a ∩ output f b).Finite)
    (hne : ∃ a b, f a ≠ f b) :
    ∃ (U V : Set X) (m : ℕ), IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ∀ a ∈ U, ∀ b ∈ V, output f a ∩ output f b ⊆ Iic m := by
  by_contra h
  let R (n : ℕ) := {a | n ∈ output f a}
  have ho (n : ℕ) : IsOpen (R n) :=
    (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply n).comp hf)
  let G (m : ℕ) := ⋃ n : {n : ℕ // m < n}, R n ×ˢ R n
  have op (m) : IsOpen (G m) := isOpen_iUnion fun n => (ho n).prod (ho n)
  have de (m) : Dense (G m) := by
    apply dense_iff_inter_open.mpr
    rintro W hw ⟨⟨x,y⟩,hxy⟩
    obtain ⟨U,V,hu,hv,hx,hy,hsub⟩ := isOpen_prod_iff.mp hw x y hxy
    by_contra hn
    apply h
    refine ⟨U,V,m,hu,hv,⟨x,hx⟩,⟨y,hy⟩,fun a ha b hb n hm => ?_⟩
    exact le_of_not_gt fun hlt =>
      hn ⟨(a,b),hsub ⟨ha,hb⟩,mem_iUnion.mpr ⟨⟨n,hlt⟩,hm⟩⟩
  have eq : (fun p : X × X => f p.1) = (fun p : X × X => f p.2) := by
    apply Continuous.ext_on (dense_iInter_of_isOpen_nat op de)
      (hf.comp continuous_fst) (hf.comp continuous_snd)
    intro p hp
    by_contra hne'
    apply (infinite_of_forall_exists_gt (s := output f p.1 ∩ output f p.2) ?_)
      (had _ _ hne')
    intro m
    obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hp m)
    exact ⟨n,hn,n.property⟩
  obtain ⟨a,b,hab⟩ := hne
  exact hab (congrFun eq (a,b))

/-- A nonempty open pair of witness sets with uniformly bounded intersection
cannot both keep hitting every infinite subbranch. -/
theorem uniform_constant (hf : Continuous f)
    (had : ∀ a b, f a ≠ f b → (output f a ∩ output f b).Finite)
    (hx : x.Infinite) (h : ∀ U : Set X, IsOpen U → U.Nonempty →
      ∀ y ⊆ x, y.Infinite → y ∈ Hit e f U) : ∀ a b, f a = f b := by
  intro a b
  by_contra hab
  obtain ⟨U,V,m,hu,hv,hU,hV,hsep⟩ := separated hf had ⟨a,b,hab⟩
  let W := (⋃ u ∈ U, output f u) \ Iic m
  obtain ⟨y,hy,hi,hc⟩ := edge_decision e hx W
  rcases hc with hc | hc
  · obtain ⟨v,hv',hv''⟩ := h V hv hV y hy hi
    obtain ⟨n,⟨⟨i,j,hij,rfl⟩,hm⟩⟩ := hv''.nonempty
    have hw := hc i hij.1 j hij.2.1 hij.2.2.1
    obtain ⟨u,hu',hu''⟩ := mem_iUnion₂.mp hw.1
    exact hw.2 (hsep u hu' v hv' ⟨hu'',hm⟩)
  · obtain ⟨u,hu',hu''⟩ := h U hu hU y hy hi
    obtain ⟨n,⟨⟨i,j,hij,rfl⟩,hm⟩,hn⟩ := hu''.exists_gt m
    exact hc i hij.1 j hij.2.1 hij.2.2.1 ⟨mem_iUnion₂.mpr ⟨u,hu',hm⟩,not_le.mpr hn⟩

/-- Subclaim 17 in closed-core form. All genuine hits on all infinite
subbranches have a single common value, even with many names for it. -/
theorem witness_unique (hf : Continuous f)
    (had : ∀ a b, f a ≠ f b → (output f a ∩ output f b).Finite)
    (hx : x.Infinite) (h : UniformHits e f x) :
    ∀ a b, (∃ y ⊆ x, y.Infinite ∧ (hat e y ∩ output f a).Infinite) →
      (∃ z ⊆ x, z.Infinite ∧ (hat e z ∩ output f b).Infinite) → f a = f b := by
  let W := {a | ∃ y ⊆ x, y.Infinite ∧ (hat e y ∩ output f a).Infinite}
  let K := closure W
  haveI : PolishSpace K := isClosed_closure.polishSpace
  let g (a : K) := f a.val
  have live (U : Set K) (hu : IsOpen U) (hne : U.Nonempty)
      (z : Set ℕ) (hz : z ⊆ x) (hi : z.Infinite) : z ∈ Hit e g U := by
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨a,ha⟩ := hne
    obtain ⟨b,hb,y,hy,hi',hh⟩ := mem_closure_iff.mp a.property V hv ha
    obtain ⟨c,hc,hc'⟩ := h V hv y hy hi' z hz hi ⟨b,hb,hh⟩
    have hW : c ∈ W := ⟨z,hz,hi,hc'⟩
    exact ⟨⟨c,subset_closure hW⟩,hc,hc'⟩
  intro a b ha hb
  have hg : Continuous g := hf.comp continuous_subtype_val
  exact uniform_constant hg (fun u v => had u.val v.val) hx live
    ⟨a,subset_closure (show a ∈ W from ha)⟩ ⟨b,subset_closure (show b ∈ W from hb)⟩

end InfinitaryCombinatorics.MADTheory.Neighbour
