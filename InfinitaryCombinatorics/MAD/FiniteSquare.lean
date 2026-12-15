import InfinitaryCombinatorics.MAD.ShelahSteprans
import InfinitaryCombinatorics.Filters.Preservation

/-!
# The finite square as an obstruction

A. Kwela, *Unboring ideals*, Propositions 2.5(b) and 2.6 (Fin² case).
Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemmas 9 and 10.
O. Guzmán, *Katětov order on MAD families*, Lemma 11.

All three orders below use pullbacks. A bijective reduction witnesses
containment of an isomorphic copy, not equality of the ideals.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set PcfProject.Ideal

variable {X Y : Type} {I : SetIdeal X} {J : SetIdeal Y}

/-- Write the direction of the actual map explicitly: the domain is the
carrier of the right-hand ideal in I ≤K J. -/
def KatetovMap (I : SetIdeal X) (J : SetIdeal Y) (f : Y → X) : Prop :=
  ∀ s : Set X, I.Small (· ∈ s) → J.Small (· ∈ (f ⁻¹' s : Set Y))

theorem katetovMap_iff_image {f : Y → X} : KatetovMap I J f ↔
    ∀ a : Set Y, Positive J a → Positive I (f '' a) := by
  refine ⟨fun h a ha hs => ha (J.subset_small (h _ hs)
    (fun _ hx => mem_image_of_mem _ hx)),fun h s hs => ?_⟩
  by_contra hn
  exact h _ hn (I.subset_small hs (fun _ hx => image_preimage_subset _ _ hx))

/-- I ⊑ J: a bijection pulls every I-small set back to a J-small set. -/
def CopyBelow (I : SetIdeal X) (J : SetIdeal Y) : Prop :=
  ∃ e : Y ≃ X, KatetovMap I J e

theorem CopyBelow.kb (h : CopyBelow I J) : KatetovBlass I J := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun _ hs => hs.preimage e.injective.injOn,he⟩

/-- An injective reduction can be made bijective by changing it only on
one infinite small set. -/
theorem KatetovMap.copyBelow [Countable X] {f : Y → X} (h : KatetovMap I J f)
    (hi : Function.Injective f) {s : Set Y} (hs : J.Small (· ∈ s)) (hin : s.Infinite) :
    CopyBelow I J := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat X
  let e := hin.natEmbedding s
  let g (x : X) := (e (c x)).val
  have hi' : Function.Injective g :=
    Subtype.val_injective.comp (e.injective.comp hc)
  obtain ⟨k,hk,hk'⟩ := Function.Embedding.schroeder_bernstein_of_rel hi hi'
    (fun y x => y ∈ s ∨ f y = x) (fun _ => Or.inr rfl)
    (fun x => Or.inl (e (c x)).property)
  refine ⟨Equiv.ofBijective k hk,fun a ha => J.subset_small (J.union_small hs (h a ha)) ?_⟩
  intro y hy
  change k y ∈ a at hy
  rcases hk' y with h'|h'
  · exact Or.inl h'
  · exact Or.inr (show f y ∈ a from h'.symm ▸ hy)

theorem ShelahSteprans.of_katetov (h : ShelahSteprans I) (hr : Katetov I J) :
    ShelahSteprans J := by
  obtain ⟨f,hf⟩ := hr
  intro F hp
  have pos : FinPositive I (Set.image f '' F) := by
    constructor
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨(hp.1 _ hs).1.image f,(hp.1 _ hs).2.image f⟩
    intro a ha
    obtain ⟨s,hs,hd⟩ := hp.2 _ (hf a ha)
    refine ⟨_,mem_image_of_mem _ hs,disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ he
    exact disjoint_left.mp hd hx he
  obtain ⟨a,ha,hi⟩ := h _ pos
  refine ⟨_,hf _ ha,fun he => hi ((he.image (Set.image f)).subset ?_)⟩
  rintro _ ⟨⟨s,hs,rfl⟩,hsub⟩
  exact ⟨s,⟨hs,image_subset_iff.mp hsub⟩,rfl⟩

/-- Indexed partitions may have finite or empty pieces. -/
def WeakPIdeal (J : SetIdeal Y) : Prop :=
  ∀ r : Y → ℕ, (∀ n, J.Small (· ∈ {y | r y = n})) →
    ∃ b : Set Y, Positive J b ∧ ∀ n, {y ∈ b | r y = n}.Finite

/-- The Fubini square, not the ideal of sets with all sections finite. -/
abbrev finiteSquare : SetIdeal (ℕ × ℕ) := product (finiteSet ℕ) (finiteSet ℕ)

theorem finiteSquare_small (s : Set (ℕ × ℕ)) :
    finiteSquare.Small (· ∈ s) ↔ {n | {m | (n,m) ∈ s}.Infinite}.Finite := Iff.rfl

theorem finiteSquare_rows {s : Set ℕ} (hs : s.Finite) :
    finiteSquare.Small (· ∈ {p : ℕ × ℕ | p.1 ∈ s}) := by
  apply (finiteSquare_small _).mpr
  exact hs.subset fun i hi => by
    by_contra hm
    exact hi (finite_empty.subset (fun _ he => hm he))

theorem finiteSquare_ss : ShelahSteprans finiteSquare := by
  intro F hp
  choose t ht hd using fun n => hp.2 _ (finiteSquare_rows (finite_le_nat n))
  let b := ⋃ n, t n
  have row (i : ℕ) : {j | (i,j) ∈ b}.Finite := by
    apply (((finite_lt_nat i).biUnion fun k _ => (hp.1 _ (ht k)).1).image Prod.snd).subset
    intro j hj
    obtain ⟨n,hn⟩ := mem_iUnion.mp hj
    have hni : n < i := lt_of_not_ge fun h => disjoint_left.mp (hd n) hn h
    exact ⟨(i,j),mem_iUnion₂.mpr ⟨n,hni,hn⟩,rfl⟩
  refine ⟨b,(finiteSquare_small _).mpr (finite_empty.subset fun i hi => hi (row i)),fun he => ?_⟩
  have hfin := (he.sUnion fun _ hs => (hp.1 _ hs.1).1).image Prod.fst
  obtain ⟨n,hn⟩ := hfin.bddAbove
  obtain ⟨p,hp'⟩ := (hp.1 _ (ht n)).2
  exact disjoint_left.mp (hd n) hp' (hn (mem_image_of_mem _ (show
    p ∈ ⋃₀ {s ∈ F | s ⊆ b} from ⟨t n,⟨ht n,subset_iUnion t n⟩,hp'⟩)))

theorem WeakPIdeal.not_finiteSquare (h : WeakPIdeal J) : ¬ Katetov finiteSquare J := by
  rintro ⟨f,hf⟩
  obtain ⟨b,hb,hrow⟩ := h (fun x => (f x).1)
    (fun n => hf _ (finiteSquare_rows (finite_singleton n)))
  refine hb (J.subset_small (hf (f '' b) ?_) (fun _ he => mem_image_of_mem _ he))
  refine (finiteSquare_small _).mpr (finite_empty.subset fun i hi => hi ?_)
  apply ((hrow i).image (fun x => (f x).2)).subset
  rintro j ⟨x,hx,h⟩
  exact ⟨x,⟨hx,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩

theorem small_finite_fibers {r : Y → ℕ} (hr : ∀ i, J.Small (· ∈ {x | r x = i}))
    {u : Set ℕ} (hu : u.Finite) : J.Small (· ∈ (r ⁻¹' u : Set Y)) := by
  induction u, hu using Set.Finite.induction_on with
  | empty => exact J.empty_small
  | @insert i u _ _ ih =>
    rw [← singleton_union,preimage_union]
    exact J.union_small (hr i) ih

/-- Failure of weak P gives a bijective witness, not only a Katětov map. -/
theorem finiteSquare_copy_of_not_weakP [Countable Y] (hj : J.IsProper)
    (hn : ¬ WeakPIdeal J) : CopyBelow finiteSquare J := by
  unfold WeakPIdeal at hn
  push Not at hn
  obtain ⟨r,hr,hbad⟩ := hn
  obtain ⟨n,hn⟩ := hbad Set.univ hj
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat Y
  let f (x : Y) := (r x,c x)
  have hi : Function.Injective f := fun _ _ e => hc (congrArg Prod.snd e)
  have hs : {x | r x = n}.Infinite := by
    apply hn.mono
    exact fun _ he => he.2
  refine KatetovMap.copyBelow ?_ hi (hr n) hs
  intro a ha
  let D := {i | {m | (i,m) ∈ a}.Infinite}
  have hd : D.Finite := (finiteSquare_small _).mp ha
  let b := (f ⁻¹' a) \ (r ⁻¹' D)
  have hb : J.Small (· ∈ b) := by
    by_contra h
    obtain ⟨i,hi'⟩ := hbad b h
    have hn : i ∉ D := by
      obtain ⟨x,⟨_,hx⟩,he⟩ := hi'.nonempty
      exact fun h' => hx (show r x ∈ D from he.symm ▸ h')
    exact hi' (((not_infinite.mp hn).preimage hc.injOn).subset (fun x hx => by
      change (i,c x) ∈ a
      rw [← hx.2]
      exact hx.1.1))
  exact J.subset_small (J.union_small hb (small_finite_fibers hr hd))
    fun x hx => or_iff_not_imp_right.mpr fun he => ⟨hx,he⟩

theorem weakP_iff_not_finiteSquare [Countable Y] (hj : J.IsProper) :
    WeakPIdeal J ↔ ¬ Katetov finiteSquare J :=
  ⟨WeakPIdeal.not_finiteSquare,fun h => by
    by_contra hn
    exact h (finiteSquare_copy_of_not_weakP hj hn).kb.katetov⟩

theorem finiteSquare_orders [Countable Y] (hj : J.IsProper) :
    (Katetov finiteSquare J ↔ KatetovBlass finiteSquare J) ∧
    (KatetovBlass finiteSquare J ↔ CopyBelow finiteSquare J) := by
  have h (hk : Katetov finiteSquare J) : CopyBelow finiteSquare J :=
    finiteSquare_copy_of_not_weakP hj (fun hw => hw.not_finiteSquare hk)
  exact ⟨⟨fun hk => (h hk).kb,KatetovBlass.katetov⟩,⟨fun hk => h hk.katetov,CopyBelow.kb⟩⟩

theorem ss_of_not_weakP [Countable Y] (hj : J.IsProper) (hn : ¬ WeakPIdeal J) :
    ShelahSteprans J :=
  finiteSquare_ss.of_katetov (finiteSquare_copy_of_not_weakP hj hn).kb.katetov

end InfinitaryCombinatorics.SetIdeal
