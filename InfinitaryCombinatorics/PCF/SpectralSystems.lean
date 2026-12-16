import InfinitaryCombinatorics.PCF.ClosedSmooth

/-!
# Simultaneously closed and nested generators for spectral labels

Combining the enlargement technique (cf. Abraham–Magidor §6) with the
closed smooth construction (Shelah, Sh:430, Claim 6.7), we get a test
for the *entire PCF spectrum of a generator* using inclusions on any
small list of labels. This applies to pcf(A) itself as a label set when
the part of A at most its cardinality takes only finitely many values.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v w
variable {I R : Type u} {X : Type v} {Y : Type w} {a : I → Cardinal.{u}}
  {b : X → Cardinal.{u}} {B : X → Set I} {τ : Cardinal.{u}}

/-- For a prescribed family of labels, membership in the spectrum of a
generator is reflected by inclusion, even for labels not in the product.
The reverse direction follows when the labels themselves are possible. -/
structure SpectralSystem (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) : Prop where
  generates : ∀ x, Generates a (b x) (B x)
  closed : ∀ x, pcfClosure a (B x) = B x
  nested : ∀ x y, OnSupport a (B x) (b y) → B y ⊆ B x

theorem SpectralSystem.support_iff (h : SpectralSystem a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (x y : X)
    (hy : Possible a (b y)) : OnSupport a (B x) (b y) ↔ B y ⊆ B x := by
  refine ⟨h.nested x y,fun hs => ?_⟩
  obtain ⟨_,U,hu,ht⟩ := hy
  exact ⟨U,hu,fun hx => ultra_generator hr hp (h.generates y) hu ht
    (U.subset_small hx hs),ht⟩

theorem SpectralSystem.saturated (h : SpectralSystem a b B)
    (x : X) {i j : I} (hi : a i = a j) :
    i ∈ B x ↔ j ∈ B x := by
  rw [← h.closed x]
  exact Iff.of_eq (congrArg (OnSupport a (B x)) hi)

theorem SpectralSystem.reindex (h : SpectralSystem a b B)
    (p : R → I) (q : Y → X) (hr : ∀ i, (a i).IsRegular) (hp : ∀ r, #R < a (p r)) :
    SpectralSystem (a ∘ p) (b ∘ q) (fun y => p ⁻¹' B (q y)) := by
  refine ⟨fun y => (h.generates _).comap p hr hp,
    fun y => closed_preimage p hr hp (h.closed _),fun x y hs => ?_⟩
  apply preimage_mono
  apply h.nested
  exact ((onSupport_image_local (τ := b (q y)) p hr (p ⁻¹' B (q x))
    (fun i _ => (mk_set_le _).trans_lt (hp i))).mpr hs).mono (image_preimage_subset _ _)

theorem SpectralSystem.smooth {X : Type u} {b : X → Cardinal.{u}} {B : X → Set I}
    (h : SpectralSystem a b B) (hr : ∀ i, (a i).IsRegular) : SmoothOn a b B := by
  refine ⟨h.generates,fun x y i hi he => h.nested x y ?_⟩
  rw [← he]
  exact subset_pcfClosure hr _ hi

theorem spectral_self (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B, SpectralSystem a a B := by
  obtain ⟨B,h,hc⟩ := closed_smooth_generators hr hp
  exact ⟨B,h.generates,hc,fun x y hy => h.transitive x y y ((hc x).subset hy) rfl⟩

variable {L : Type u} {k : L → Cardinal.{u}}

/-- Before restriction this is a closed smooth system on the enlarged
domain I ⊕ L. Any spectral label of a generator in the restricted system
still yields an actual inclusion of generators. -/
theorem spectral_small (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hx : ∀ i, #L < a i) (hk : ∀ x, Possible a (k x)) :
    ∃ B, SpectralSystem a k B := by
  obtain ⟨hreg,hprog,_⟩ := smooth_enlargement hr hp hx hk
  obtain ⟨D,hD⟩ := spectral_self hreg hprog
  exact ⟨_,hD.reindex Sum.inl Sum.inr hreg hp⟩

/-- Finitely many low *values* can be discarded, even when their
multiplicities are arbitrary and |L| reaches the least factor. -/
theorem spectral_of_finite_initial (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic #L).Finite) (hk : ∀ x, Possible a (k x)) :
    ∃ B, SpectralSystem a k B ∧
      (∀ x, k x ≤ #L → B x = {i | a i ≤ k x}) ∧
      ∀ x, #L < k x → B x ⊆ {i | #L < a i} := by
  let T := {i | #L < a i}
  let Y := {x | #L < k x}
  let c (i : T) := a i.val
  let d (x : Y) := k x.val
  have hs (x : Y) : (belowIdeal a (d x)).Small (· ∈ Tᶜ) := by
    apply (belowIdeal a _).subset_small
      (finite_values_small hr hp hl (fun _ hν => hν.2.trans_lt x.property))
    exact fun _ hi => ⟨mem_range_self _,Set.mem_Iic.mpr (le_of_not_gt hi)⟩
  have hc (x : Y) : Possible c (d x) :=
    (hk x.val).on_compl_small hr (hs x)
  obtain ⟨C,hg⟩ := spectral_small (fun i : T => hr i.val)
    (fun i => (mk_set_le T).trans_lt (hp i.val))
    (fun i => (mk_set_le Y).trans_lt i.property) hc
  let B (x) : Set I := if hx : #L < k x then Subtype.val '' C ⟨x,hx⟩
    else {i | a i ≤ k x}
  have hlow (x) (hx : k x ≤ #L) : B x = {i | a i ≤ k x} := dif_neg hx.not_gt
  have hhigh (x) (hx : #L < k x) : B x = Subtype.val '' C ⟨x,hx⟩ := dif_pos hx
  have hm (x) (hx : #L < k x) : B x ⊆ T := by
    rw [hhigh x hx]
    rintro _ ⟨i,_,rfl⟩
    exact i.property
  have gen (x) : Generates a (k x) (B x) := by
    rcases le_or_gt (k x) #L with hx | hx
    · rw [hlow x hx]
      exact initial_generator hr hp (hl.subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr hx)))
    rw [hhigh x hx]
    exact Generates.extend_support hr hp (hg.generates ⟨x,hx⟩) (hs ⟨x,hx⟩)
  have bound (x) (ν) (h : OnSupport a (B x) ν) : ν ≤ k x :=
    Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (gen x).small _ h)
  refine ⟨B,⟨gen,fun x => ?_,fun x y hy => ?_⟩,hlow,hm⟩
  · rcases le_or_gt (k x) #L with hx | hx
    · refine Subset.antisymm ?_ (subset_pcfClosure hr _)
      intro i hi
      rw [hlow x hx]
      exact bound x (a i) hi
    rw [hhigh x hx]
    exact closed_tail_image hr hp (hg.closed ⟨x,hx⟩)
  rcases le_or_gt (k x) #L with hx | hx
  · rw [hlow x hx]
    exact fun i hi => ((gen y).le hr hi).trans (bound x _ hy)
  obtain ⟨i,hle⟩ := ((possible_restrict_iff hr _).mpr hy).lower (fun i => hr i.val)
  have hy' := (show #L < a i.val from hm x hx i.property).trans_le hle
  rw [hhigh x hx] at hy ⊢
  rw [hhigh y hy']
  apply image_mono
  exact hg.nested ⟨x,hx⟩ ⟨y,hy'⟩
    ((onSupport_image_local Subtype.val hr _ (fun i _ =>
      (mk_set_le _).trans_lt ((mk_set_le _).trans_lt (hp i.val)))).mp hy)

/-- A set of labels in the next universe is allowed. Count its actual
cardinality, without charging repetitions in an indexing family. -/
theorem spectral_set (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {Λ : Set Cardinal.{u}} (hle : #Λ ≤ Cardinal.lift.{u+1,u} τ)
    (hl : (range a ∩ Iic τ).Finite) (hb : ∀ ν ∈ Λ, Possible a ν) :
    ∃ C, SpectralSystem a (fun x : Λ => x.val) C := by
  have hcard : Nonempty (Λ ↪ Point τ) := by
    rw [← lift_mk_le',show #(Point τ) = τ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact hle
  obtain ⟨e⟩ := hcard
  let p := Equiv.ofInjective e e.injective
  let k (x : range e) := (p.symm x).val
  have he : #(range e) ≤ τ := (mk_set_le (range e)).trans_eq (mk_ord_toType _)
  have hlow : (range a ∩ Iic #(range e)).Finite :=
    hl.subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr he))
  obtain ⟨C,hg,_⟩ := spectral_of_finite_initial (k := k) hr hp hlow
    (fun x => hb _ (p.symm x).property)
  have eq : k ∘ p = fun x : Λ => x.val := funext fun x =>
    congrArg Subtype.val (p.symm_apply_apply x)
  rw [← eq]
  exact ⟨_,hg.reindex id p hr hp⟩

/-- All possible cofinalities as labels on the *original* domain. -/
theorem spectral_full (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic (2 ^ #I)).Finite) :
    ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C := by
  apply spectral_set (Λ := {ν | Possible a ν}) hr hp _ hl (fun _ h => h)
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have he : {ν | Possible a ν} = ∅ := eq_empty_of_forall_notMem fun _ h => by
      obtain ⟨i,_⟩ := (show Possible a _ from h).lower hr
      exact hi.false i
    simp [he]
  | inr hi =>
    obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
    rw [show {ν | Possible a ν} = range k from Set.ext hk]
    have he := mk_range_le_lift (f := k)
    rw [lift_id'.{u,u+1},mk_set] at he
    exact he

/-- Concentration on an arbitrary intersection follows from one
generator for the target label, not completeness of the witnessing
ideal over the family of supports. -/
theorem SpectralSystem.eventually_iInter (h : SpectralSystem a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) {J : Ideal I} {y : X}
    (hy : (b y).IsRegular) (hc : HasTrueCofinality (frame a J) (length (b y)))
    (r : Y → X) (hf : ∀ t, OnSupport a (B (r t)) (b y)) :
    J.Eventually (· ∈ (⋂ t, B (r t) : Set I)) :=
  J.eventually_mono ((h.generates y).eventually_of_tcf hr hp hy hc)
    (fun _ hi => mem_iInter.mpr fun t => h.nested _ _ (hf t) hi)

theorem SpectralSystem.complete_inter (h : SpectralSystem a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (y : X)
    (r : Y → X) (S : Set I) (σ : Cardinal.{u}) :
    CompleteOn a (S ∩ ⋂ t, B (r t)) σ (b y) ↔
      CompleteOn a S σ (b y) ∧ ∀ t, OnSupport a (B (r t)) (b y) := by
  constructor
  · intro hm
    refine ⟨hm.mono inter_subset_left,fun t => ?_⟩
    obtain ⟨hy,J,hj,_,he,hc⟩ := hm
    exact (completeOn_aleph0_iff hr).mp
      ⟨hy,J,hj,complete_aleph0 J,J.eventually_mono he
        (fun _ hi => mem_iInter.mp hi.2 t),hc⟩
  rintro ⟨⟨hy,J,hj,hσ,he,hc⟩,hf⟩
  exact ⟨hy,J,hj,hσ,J.eventually_and he (h.eventually_iInter hr hp hy hc r hf),hc⟩

theorem SpectralSystem.inter (h : SpectralSystem a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (y : X)
    (r : Y → X) (S : Set I) :
    OnSupport a (S ∩ ⋂ t, B (r t)) (b y) ↔
      OnSupport a S (b y) ∧ ∀ t, OnSupport a (B (r t)) (b y) := by
  simpa only [completeOn_aleph0_iff hr] using h.complete_inter hr hp y r S ℵ₀

end InfinitaryCombinatorics.PCF
