import Formalizations.PullbackSpectrumMAD.External

namespace PullbackSpectrumMAD
open Set Cardinal
open scoped Cardinal

theorem SelfReduction.ideal_preserving {X : Type} {A : Set (Set X)}
    (r : SelfReduction A) (n : ℕ) {s : Set X} (hs : InIdeal A s) :
    InIdeal A (r.f n ⁻¹' s) := by
  classical
  obtain ⟨F,hF,hsmall⟩ := hs
  let lab (a : F) : Set X := (r.π n ⟨a.val,hF a.val a.property⟩).val
  let G : Finset (Set X) := F.attach.image lab
  refine ⟨G,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (r.π n ⟨a.val,hF a.val a.property⟩).property
  · have hf := hsmall.preimage (r.injective n).injOn
    have hf' : (⋃ a : F, (r.f n ⁻¹' a.val) \ lab a).Finite :=
      finite_iUnion fun a => r.contained n ⟨a.val,hF a.val a.property⟩
    exact (hf.union hf').subset (by
      rintro x ⟨hx,hn⟩
      by_cases h : r.f n x ∈ ⋃ a ∈ F,a
      · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp h
        right
        refine mem_iUnion.mpr ⟨⟨a,ha⟩,hxa,?_⟩
        intro hxl
        apply hn
        exact mem_iUnion₂.mpr ⟨lab ⟨a,ha⟩,Finset.mem_image.mpr ⟨_,Finset.mem_attach _ _,rfl⟩,hxl⟩
      · exact Or.inl ⟨hx,h⟩)

theorem ideal_infinite_hits_finite {X : Type} {A : Set (Set X)} (hA : AD A)
    {s : Set X} (hs : InIdeal A s) : {a : A | (s∩a.val).Infinite}.Finite := by
  classical
  obtain ⟨F,hF,hsmall⟩ := hs
  let q : F → A := fun a => ⟨a.val,hF a.val a.property⟩
  refine (Set.finite_range q).subset ?_
  intro a ha
  by_contra hn
  have hF' : (⋃ b ∈ F, a.val ∩ b).Finite := F.finite_toSet.biUnion (fun b hb =>
    hA.2 a.val a.property b (hF b hb) (fun e => hn ⟨⟨b,hb⟩,Subtype.ext e.symm⟩))
  exact ha ((hsmall.union hF').subset (by
    rintro x ⟨hx,hxa⟩
    by_cases h : x ∈ ⋃ b∈F,b
    · obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,hxa,hxb⟩)
    · exact Or.inl ⟨hx,h⟩))

theorem support_eq_of_image_hit {X : Type} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (n : ℕ) (a b : A) (h : (r.f n '' b.val ∩ a.val).Infinite) :
    r.π n a = b := by
  have hi : ((r.f n ⁻¹' a.val) ∩ b.val).Infinite := by
    intro hf
    exact h ((hf.image (r.f n)).subset (by
      rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
      exact ⟨x,⟨ha,hx⟩,rfl⟩))
  apply Subtype.ext
  by_contra hn
  exact hi (finiteInter_of_almost (r.contained n a)
    (hA.2 _ (r.π n a).property _ b.property hn))

theorem image_hit_of_label {X : Type} {A : Set (Set X)} (r : SelfReduction A)
    (n : ℕ) (a b : A) (he : r.π n a = b) :
    (r.f n '' b.val ∩ a.val).Infinite := by
  have hh := infinite_almost (r.infinite n a) (r.contained n a)
  rw [he] at hh
  exact (hh.image (r.injective n).injOn).mono (by
    rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
    exact ⟨⟨x,hb,rfl⟩,hx⟩)

def WeakTight {X : Type} (A : Set (Set X)) : Prop :=
  ∀ s : ℕ→Set X, (∀ n, ¬InIdeal A (s n)) →
    ∃ a ∈ A, {n | (s n∩a).Infinite}.Infinite

def BadImage {X : Type} {A : Set (Set X)} (r : SelfReduction A) (n : ℕ) : Set A :=
  {b | ¬ InIdeal A (r.f n '' b.val)}

theorem weakTight_bad_finite {X : Type} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (ht : WeakTight A) (n : ℕ) : (BadImage r n).Finite := by
  by_contra! hi
  let e := (hi : (BadImage r n).Infinite).natEmbedding
  let g (k : ℕ) : A := (e k).val
  have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
  obtain ⟨a,ha,hh⟩ := ht (fun k => r.f n '' (g k).val) (fun k => (e k).property)
  obtain ⟨k,hk⟩ := hh.nonempty
  obtain ⟨j,hj,hjn⟩ := hh.exists_notMem_finite (finite_singleton k)
  have hk' := support_eq_of_image_hit hA r n ⟨a,ha⟩ (g k) hk
  have hj' := support_eq_of_image_hit hA r n ⟨a,ha⟩ (g j) hj
  exact hjn (hg (hj'.symm.trans hk'))

theorem small_image_fiber_finite {X : Type} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (n : ℕ) {b : A} (hb : b ∉ BadImage r n) :
    {a | r.π n a = b}.Finite := by
  classical
  have h : InIdeal A (r.f n '' b.val) := Classical.byContradiction hb
  exact (ideal_infinite_hits_finite hA h).subset (fun a ha => image_hit_of_label r n a b ha)

theorem countable_fibers_hit_bound {L : Type} (π : ℕ→L→L)
    (D : Set L) (hD : ℵ₀≤#D)
    (hf : ∀ n b, #{a : L | π n a=b}≤ℵ₀) :
    #{a : L | ∃ n, π n a ∈ D}≤#D := by
  let Y (n : ℕ) : Set L := ⋃ b : D, {a | π n a=b.val}
  have hY (n) : #(Y n)≤#D :=
    mk_iUnion_le_of_bound hD le_rfl (fun b => (hf n b.val).trans hD)
  refine (Cardinal.mk_le_mk_of_subset (s := {a : L | ∃n,π n a∈D}) (t := ⋃n,Y n) ?_).trans
    (mk_countableUnion_le hD hY)
  rintro a ⟨n,hn⟩
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨π n a,hn⟩,rfl⟩⟩

theorem weakTight_hit_bound {X : Type} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (ht : WeakTight A)
    (hQ : ∀ E : Set A, #E≤ℵ₀ → #(InfiniteHits r E)≤ℵ₀)
    (D : Set A) (hD : ℵ₀≤#D) : #(InfiniteHits r D)≤#D := by
  classical
  let E := ⋃ n, BadImage r n
  have hE : #E≤ℵ₀ := mk_countableUnion_le le_rfl (fun n =>
    Cardinal.le_aleph0_iff_set_countable.mpr (weakTight_bad_finite hA r ht n).countable)
  let G (n : ℕ) : Set A := ⋃ b : ↥(D \ E : Set A), {a | r.π n a=b.val}
  have hG (n) : #(G n)≤#D :=
    mk_iUnion_le_of_bound hD (Cardinal.mk_le_mk_of_subset sdiff_subset)
      (fun b => (Cardinal.le_aleph0_iff_set_countable.mpr
        (small_image_fiber_finite hA r n (fun h => b.property.2 (mem_iUnion.mpr ⟨n,h⟩))).countable).trans hD)
  have hs : InfiniteHits r D ⊆ InfiniteHits r E ∪ ⋃n,G n := by
    intro a ha
    by_cases h : ∃ n, r.π n a ∈ D \ E
    · obtain ⟨n,hn⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨r.π n a,hn⟩,rfl⟩⟩)
    · left
      refine ha.mono ?_
      intro n hn
      by_contra hn'
      exact h ⟨n,hn,hn'⟩
  exact (Cardinal.mk_le_mk_of_subset hs).trans ((Cardinal.mk_union_le _ _).trans
    ((add_le_add ((hQ E hE).trans hD) (mk_countableUnion_le hD hG)).trans_eq (Cardinal.add_eq_self hD)))

theorem SpectrumWitness.countable_Q {X : Type} (W : SpectrumWitness X) (E : Set W.A)
    (hE : #E≤ℵ₀) : #(InfiniteHits W.r E)≤ℵ₀ := by
  obtain ⟨D,hD,hcard⟩ := enlarge_card (A:=E) le_rfl hE
    (Cardinal.aleph0_lt_continuum.le.trans_eq W.card.symm)
  have hsub : InfiniteHits W.r E ⊆ InfiniteHits W.r D := fun _ ha => ha.mono (fun _ hn => hD hn)
  have hu := W.upper D hcard.symm.le
  rw [hcard,spectrumF_aleph0] at hu
  exact (Cardinal.mk_le_mk_of_subset hsub).trans hu

theorem SpectrumWitness.not_weakTight_at_jump {X : Type} (W : SpectrumWitness X)
    {μ : Cardinal.{0}} (hμ : ℵ₀<μ) (hc : μ<𝔠) (hcf : μ.ord.cof=ℵ₀) : ¬ WeakTight W.A := by
  intro h
  obtain ⟨D,hD,_,hQ⟩ := W.maxima μ hμ.le hc.le
  have hb := weakTight_hit_bound W.mad.2.1 W.r h W.countable_Q D (hD.symm ▸ hμ.le)
  rw [hQ,hD,spectrumF,ite_eq_left ⟨hμ,hcf⟩] at hb
  exact (not_le_of_gt (Order.lt_succ μ)) hb

theorem forward_small_hit_bound {X : Type} {A : Set (Set X)} (hA : AD A)
    (r : SelfReduction A) (hSmall : ∀ n (b : A), InIdeal A (r.f n '' b.val))
    (D : Set A) (hD : ℵ₀≤#D) : #(InfiniteHits r D)≤#D := by
  have hf (n b) : #{a | r.π n a=b}≤ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr
      (small_image_fiber_finite hA r n (fun h => h (hSmall n b))).countable
  exact (Cardinal.mk_le_mk_of_subset (s := InfiniteHits r D)
    (t := {a | ∃ n,r.π n a ∈ D}) (fun a ha => ha.nonempty)).trans
    (countable_fibers_hit_bound (fun n a => r.π n a) D hD hf)

theorem iter_fiber_countable {L : Type} (ρ : L→L)
    (h : ∀ b : L, #{a | ρ a=b}≤ℵ₀) :
    ∀ m : ℕ, ∀ b : L, #{a | (ρ^[m]) a=b}≤ℵ₀ := by
  intro m
  induction m with
  | zero =>
    intro b
    have he : {a | (ρ^[0]) a=b} = {b} := by ext a; simp
    simp
  | succ m ih =>
    intro b
    let C : Set L := {a | ρ a=b}
    let F : C→Set L := fun c => {a | (ρ^[m]) a=c.val}
    have hsub : {a | (ρ^[m+1]) a=b} ⊆ ⋃ c, F c := by
      intro a ha
      refine mem_iUnion.mpr ⟨⟨(ρ^[m]) a,?_⟩,rfl⟩
      change (ρ^[m+1]) a=b at ha
      rw [Function.iterate_succ_apply'] at ha
      exact ha
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (mk_iUnion_le_of_bound le_rfl (h b) (fun c => ih c.val))

theorem power_label_base_fibers {L : Type} (π : ℕ→L→L) (ρ : L→L)
    (m : ℕ→ℕ) (hm : ∀ n, 0<m n)
    (hπ : ∀ n a, π n a=(ρ^[m n]) a)
    (hQ : ∀ D : Set L, #D≤ℵ₀ → #{a | InfHits (fun a n => π n a) a D}≤ℵ₀) :
    ∀ b, #{a | ρ a=b}≤ℵ₀ := by
  intro b
  let D := range (fun k : ℕ => (ρ^[k]) b)
  have hD : #D≤ℵ₀ := Cardinal.mk_range_le.trans_eq Cardinal.mk_nat
  refine (Cardinal.mk_le_mk_of_subset (s := {a | ρ a=b})
    (t := {a | InfHits (fun a n => π n a) a D}) ?_).trans (hQ D hD)
  intro a ha k
  refine ⟨k,le_rfl,?_⟩
  change π k a ∈ D
  rw [hπ]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hm k))
  rw [hq,Function.iterate_succ_apply]
  exact ⟨q,congrArg (ρ^[q]) ha.symm⟩

theorem preimage_almost {X Y : Type} {f : X→Y} (hf : Function.Injective f)
    {s t : Set Y} (h : AlmostSubset s t) : AlmostSubset (f ⁻¹' s) (f ⁻¹' t) := by
  exact h.preimage hf.injOn

theorem powers_label_iterate {X : Type} {A : Set (Set X)}
    (r : SelfReduction A) (f : X→X) (ρ : A→A) (hf : Function.Injective f)
    (hbase : ∀ a : A, AlmostSubset (f ⁻¹' a.val) (ρ a).val)
    (m : ℕ→ℕ) (hm : ∀ n, r.f n=f^[m n])
    (hA : AD A) : ∀ n a, r.π n a=(ρ^[m n]) a := by
  have hpow (k : ℕ) : ∀ a : A, AlmostSubset ((f^[k]) ⁻¹' a.val) ((ρ^[k]) a).val := by
    induction k with
    | zero => intro a; exact subset_almost Subset.rfl
    | succ k ih =>
      intro a
      have he : (f^[k+1]) ⁻¹' a.val = f ⁻¹' ((f^[k]) ⁻¹' a.val) := by
        ext x
        simp
      rw [he,Function.iterate_succ_apply']
      exact almost_trans (preimage_almost hf (ih a)) (hbase ((ρ^[k]) a))
  intro n a
  apply Subtype.ext
  exact unique_support hA (r.infinite n a) (r.π n a).property ((ρ^[m n]) a).property
    (r.contained n a) (hm n ▸ hpow (m n) a)

theorem SpectrumWitness.no_positive_powers_at_jump {X : Type} (W : SpectrumWitness X)
    {μ : Cardinal.{0}} (hμ : ℵ₀<μ) (hc : μ<𝔠) (hcf : μ.ord.cof=ℵ₀)
    (f : X→X) (ρ : W.A→W.A) (hf : Function.Injective f)
    (hbase : ∀ a : W.A, AlmostSubset (f ⁻¹' a.val) (ρ a).val)
    (m : ℕ→ℕ) (hm : ∀ n, 0<m n) (hfm : ∀ n, W.r.f n=f^[m n]) : False := by
  have hπ := powers_label_iterate W.r f ρ hf hbase m hfm W.mad.2.1
  have hb := power_label_base_fibers W.r.π ρ m hm hπ (by
    intro D hD
    have he : {a | InfHits (fun a n => W.r.π n a) a D} = InfiniteHits W.r D := by
      ext a
      change InfHits (fun a n => W.r.π n a) a D ↔ {n | W.r.π n a∈D}.Infinite
      exact infHits_iff_infinite _ _ _
    rw [he]
    exact W.countable_Q D hD)
  have hfib (n b) : #{a : W.A | W.r.π n a=b}≤ℵ₀ := by
    have he : {a : W.A | W.r.π n a=b}={a | (ρ^[m n]) a=b} := by ext a; simp [hπ]
    rw [he]
    exact iter_fiber_countable ρ hb (m n) b
  obtain ⟨D,hD,_,hQ⟩ := W.maxima μ hμ.le hc.le
  have hbound := (Cardinal.mk_le_mk_of_subset
    (s := InfiniteHits W.r D) (t := {a | ∃n,W.r.π n a∈D}) (fun a ha => ha.nonempty)).trans
      (countable_fibers_hit_bound W.r.π D (hD.symm ▸ hμ.le) hfib)
  rw [hQ,hD,spectrumF,ite_eq_left ⟨hμ,hcf⟩] at hbound
  exact (not_le_of_gt (Order.lt_succ μ)) hbound

end PullbackSpectrumMAD
