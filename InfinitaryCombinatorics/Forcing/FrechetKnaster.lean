import InfinitaryCombinatorics.Forcing.FrechetLinked
import InfinitaryCombinatorics.Partitions.PairPartition
import InfinitaryCombinatorics.Partitions.DushnikMiller

/-! Fréchet-Knaster forcing. The indexed and subset versions agree at
regular infinite cardinals. The indexed form handles repeated conditions
when witnessing failure of strong unboundedness. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P : Type u} [Preorder P] {A : Set P} {κ : Cardinal.{u}}

def FrechetKnaster (κ : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ A : Set P, #A = κ → ∃ D ⊆ A, #D = κ ∧ FrechetLinked D

theorem FrechetLinked.mono (h : FrechetLinked A) {D : Set P} (sub : D ⊆ A) :
    FrechetLinked D := fun p hp => h p (fun i => sub (hp i))

theorem frechet_singleton (p : P) : FrechetLinked {p} := by
  intro f hf
  refine ⟨p,fun q l n => ⟨n,le_rfl,q,le_rfl,?_⟩⟩
  exact l.trans_eq (mem_singleton_iff.mp (hf n)).symm

theorem FrechetKnaster.indexed (reg : κ.IsRegular) (h : FrechetKnaster κ P)
    {I : Type u} (size : #I = κ) (p : I → P) :
    ∃ U : Set I, #U = κ ∧ FrechetLinked (p '' U) := by
  rcases (mk_range_le (f := p) |>.trans_eq size).eq_or_lt with eq | lt
  · obtain ⟨D,sub,big,fr⟩ := h (range p) eq
    have e : p '' (p ⁻¹' D) = D := image_preimage_eq_of_subset sub
    refine ⟨p ⁻¹' D,le_antisymm ((mk_set_le _).trans_eq size) ?_,by rw [e]; exact fr⟩
    have le : #(p '' (p ⁻¹' D)) ≤ #(p ⁻¹' D) := mk_image_le
    rw [e] at le
    exact big.ge.trans le
  let q : I → range p := rangeFactorization p
  obtain ⟨a,ha⟩ := full_size_fiber q (reg.aleph0_le.trans_eq size.symm)
    (by rw [size,reg.cof_ord]; exact lt)
  refine ⟨_,ha.trans size,(frechet_singleton a.val).mono ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact congrArg Subtype.val (show q i = a from hi)

theorem frechetKnaster_of_cover {J : Type u} (reg : κ.IsRegular) (small : #J < κ)
    (s : J → Set P) (link : ∀ j, FrechetLinked (s j)) (cov : ∀ p, ∃ j, p ∈ s j) :
    FrechetKnaster κ P := by
  intro D size
  choose c hc using cov
  let f (p : D) := c p.val
  obtain ⟨j,hj⟩ := full_size_fiber f (reg.aleph0_le.trans_eq size.symm)
    (by rw [size,reg.cof_ord]; exact small)
  let g : (f ⁻¹' {j}) → P := fun p => p.val.val
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (Subtype.ext e)
  refine ⟨range g,range_subset_iff.mpr (fun p => p.val.property),?_,(link j).mono ?_⟩
  · simpa only [lift_id,hj,size] using mk_range_eq_of_injective inj
  rintro _ ⟨p,rfl⟩
  exact (show c (g p) = j from p.property) ▸ hc (g p)

theorem FrechetLinked.antichain (h : FrechetLinked A)
    (anti : A.Pairwise (fun p q => ¬ Compatible p q)) : A.Finite := by
  by_contra inf
  let f := (show A.Infinite from inf).natEmbedding A
  obtain ⟨r,hr⟩ := h (fun i => (f i).val) (fun i => (f i).property)
  obtain ⟨i,_,q,qr,qi⟩ := hr r le_rfl 0
  obtain ⟨j,ij,t,tq,tj⟩ := hr q qr (i+1)
  exact anti (f i).property (f j).property
    (fun e => (Nat.ne_of_lt ij) (f.injective (Subtype.ext e))) ⟨t,tq.trans qi,tj⟩

/-- The pair partition theorem turns absence of an infinite antichain
inside a linkedness piece into a linked subset of full size. -/
theorem FrechetLinked.large_linked (h : FrechetLinked A) (big : A.Infinite) :
    ∃ D ⊆ A, #D = #A ∧ Linked D := by
  classical
  haveI : Infinite A := big.to_subtype
  let c : PairColoring A Bool := ⟨fun p q => decide (¬ Compatible p.val q.val),by
    intro x y
    have symm (p q : P) : Compatible p q ↔ Compatible q p :=
      ⟨fun ⟨r,rp,rq⟩ => ⟨r,rq,rp⟩,fun ⟨r,rq,rp⟩ => ⟨r,rp,rq⟩⟩
    simp only [symm x.val y.val]⟩
  have sub (D : Set A) : Subtype.val '' D ⊆ A := image_subset_iff.mpr (fun x _ => x.property)
  have eq (D : Set A) : #(Subtype.val '' D) = #D :=
    mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn
  rcases erdos_dushnik_miller c with ⟨D,size,mono⟩ | ⟨D,size,mono⟩
  · refine ⟨_,sub D,(eq D).trans size,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    simpa [c] using mono _ hx _ hy (fun e => ne (congrArg Subtype.val e))
  · have fin := (h.mono (sub D)).antichain (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
      simpa [c] using mono _ hx _ hy (fun e => ne (congrArg Subtype.val e)))
    exact ((lt_aleph0_iff_set_finite.mpr fin).ne ((eq D).trans size)).elim

theorem FrechetKnaster.linked_subset (h : FrechetKnaster κ P) (inf : ℵ₀ ≤ κ)
    (size : κ ≤ #A) : ∃ D ⊆ A, #D = κ ∧ Linked D := by
  obtain ⟨e⟩ := (show Nonempty (κ.ord.ToType ↪ A) from (mk_ord_toType _).le.trans size)
  let p (i) := (e i).val
  have inj : Function.Injective p := fun _ _ eq => e.injective (Subtype.ext eq)
  have eq : #(range p) = κ := by
    simpa only [lift_id,mk_ord_toType] using mk_range_eq_of_injective inj
  obtain ⟨F,sub,big,fr⟩ := h _ eq
  obtain ⟨D,d,sz,link⟩ := fr.large_linked (infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (inf.trans_eq big.symm)))
  exact ⟨_,d.trans (sub.trans (range_subset_iff.mpr (fun i => (e i).property))),
    sz.trans big,link⟩

theorem FrechetKnaster.knaster (h : FrechetKnaster ℵ₁ P) : Knaster P := by
  intro A big
  have le : ℵ₁ ≤ #A := aleph_one_le_iff.mpr
    (lt_of_not_ge (fun b => big (le_aleph0_iff_set_countable.mp b)))
  obtain ⟨D,d,sz,link⟩ := h.linked_subset aleph0_lt_aleph_one.le le
  exact ⟨D,d,fun c => aleph0_lt_aleph_one.not_ge
    (sz.ge.trans (le_aleph0_iff_set_countable.mpr c)),link⟩

section Reals

variable {Q I : Type} [Preorder Q] {θ : Cardinal.{0}}

theorem SigmaFrechetLinked.knaster_at (h : SigmaFrechetLinked Q)
    (reg : θ.IsRegular) (unc : ℵ₀ < θ) : FrechetKnaster θ Q := by
  obtain ⟨s,f,c⟩ := h
  exact frechetKnaster_of_cover reg (mk_nat.trans_lt unc) s f c

variable {X Z : Type}

/-- Countably many clauses, with an arbitrary set of coordinates and
upward closed tests on the natural response at each coordinate. -/
def TestRelation (T : ℕ → X → Z → ℕ → Prop) (x : X) (g : Z → ℕ) :=
  ∃ k, ∀ z, T k x z (g z)

noncomputable def testValue (T : ℕ → X → Z → ℕ → Prop)
    (v : Z → ℕ → Completion Q) (x : X) :=
  ⨆ k, ⨅ z, event (v z) (T k x z)

theorem FrechetKnaster.strong_test (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : FrechetKnaster θ Q) {T : ℕ → X → Z → ℕ → Prop}
    (up : ∀ k x z, Monotone (T k x z))
    {x : I → X} (hx : Strong (TestRelation T) θ x)
    {v : Z → ℕ → Completion Q} (hv : PartitionName v) :
    #{i | testValue T v (x i) ≠ ⊥} < θ := by
  by_contra! many
  let D := {i | testValue T v (x i) ≠ ⊥}
  obtain ⟨e⟩ := (show Nonempty (θ.ord.ToType ↪ D) from (mk_ord_toType θ).le.trans many)
  let a (t : θ.ord.ToType) := (e t).val
  have hit (t) : ∃ k, ∃ p : Q, cone p ≤ ⨅ n, event (v n) (T k (x (a t)) n) := by
    have pos : testValue T v (x (a t)) ≠ ⊥ := (e t).property
    obtain ⟨k,hk⟩ := positive_join (v := fun k => ⨅ n, event (v n)
      (T k (x (a t)) n)) pos
    obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ hk
    exact ⟨k,p,l⟩
  choose k p le using hit
  obtain ⟨m,size⟩ := full_size_fiber k (reg.aleph0_le.trans_eq (mk_ord_toType _).symm)
    (by rw [mk_ord_toType,reg.cof_ord,mk_nat]; exact unc)
  let U := k ⁻¹' {m}
  let t (j : U) := p j.val
  obtain ⟨V,big,fr⟩ := FrechetKnaster.indexed reg h (size.trans (mk_ord_toType _)) t
  have aux (z : Z) : ∃ m, ∀ q ∈ t '' V, ∃ a ≤ m, cone q ⊓ v z a ≠ ⊥ := by
    have total : PartitionName (fun _ : ℕ => v z) :=
      ⟨fun _ => hv.1 z,fun _ => hv.2 z⟩
    exact fr.bound total 0
  choose g bound using aux
  let b (j : V) : {i | TestRelation T (x i) g} := ⟨a j.val.val,by
    refine ⟨m,fun n => ?_⟩
    obtain ⟨z,zg,pos⟩ := bound n (t j.val) (mem_image_of_mem t j.property)
    have yes : T (k j.val.val) (x (a j.val.val)) n z :=
      event_of_compatible hv pos ((le j.val.val).trans (iInf_le _ n))
    rw [show k j.val.val = m from j.val.property] at yes
    exact up m _ n zg yes⟩
  have inj : Function.Injective b := by
    intro i j eq
    have val := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext (e.injective (Subtype.ext val)))
  exact (hx.2 g).not_ge (big.ge.trans (mk_le_of_injective inj))

/-- For every bound name fewer than θ indices are even possibly bounded.
The threshold for eventual domination is thinned before using Fréchet
linkedness. -/
theorem FrechetKnaster.strong (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : FrechetKnaster θ Q) {x : I → ℕ → ℕ} (hx : Strong EventuallyLE θ x)
    {v : ℕ → ℕ → Completion Q} (hv : PartitionName v) :
    #{i | leStar (checkName _ (x i)) v ≠ ⊥} < θ := by
  have eq (i) : leStar (checkName _ (x i)) v = testValue eventualTest v (x i) :=
    leStar_ground _ hv
  simp only [eq]
  exact FrechetKnaster.strong_test reg unc h (T := eventualTest) (x := x)
    (fun _ _ _ _ _ ab ha hn => (ha hn).trans ab) hx hv

end Reals


end InfinitaryCombinatorics.Forcing
