import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Tail localization for smooth systems

Beyond the progressive enlargement, one can remove a finite set of
low **values**, not merely finitely many indices. This includes the
endpoint where the label list has cardinality min(A), and works with
repetitions of arbitrary multiplicity on the original product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {σ τ : Cardinal.{u}} {S : Set I}

/-- A generator on a support is already a generator on the ambient
product if the discarded coordinates are small at the lower threshold. -/
theorem Generates.extend_support (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) {B : Set S}
    (h : Generates (fun i : S => a i.val) τ B) (hs : (belowIdeal a τ).Small (· ∈ Sᶜ)) :
    Generates a τ (Subtype.val '' B) := by
  let p : S → I := Subtype.val
  have eq (ν : Cardinal.{u}) := below_image_iff (τ := ν) (b := a) p hr (fun i => (mk_set_le S).trans_lt (hp i.val))
  have hsmall : (belowIdeal a (Order.succ τ)).Small (· ∈ (p '' B)) :=
    (eq _ B).mpr h.small
  intro T
  constructor
  · intro ht
    have h₁ : (belowIdeal (a ∘ p) (Order.succ τ)).Small (· ∈ (p ⁻¹' T)) :=
      (eq _ _).mp ((belowIdeal a _).subset_small ht (image_preimage_subset _ _))
    have h₂ := (eq _ (p ⁻¹' T \ B)).mpr ((h _).mp h₁)
    apply (belowIdeal a τ).subset_small ((belowIdeal a τ).union_small h₂ hs)
    intro i hi
    by_cases his : i ∈ S
    · exact Or.inl ⟨⟨i,his⟩,⟨hi.1,fun hb => hi.2 ⟨⟨i,his⟩,hb,rfl⟩⟩,rfl⟩
    exact Or.inr his
  · intro ht
    exact (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ ht) hsmall)
      fun _ hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩

/-- A finite collection of labels below the cut is negligible, even
if the original family has many copies of each label. -/
theorem finite_values_small (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {F : Set Cardinal.{u}} (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) :
    (belowIdeal a τ).Small (· ∈ (a ⁻¹' F)) := by
  induction F,hf using Set.Finite.induction_on with
  | empty => exact (belowIdeal a _).empty_small
  | @insert ν F _ _ ih =>
    obtain ⟨B,hg⟩ := closed_generators_for hr hp (fun _ : PUnit.{u+1} => ν)
    have hv := (hg PUnit.unit).1
    have hm := below_mono a (Order.succ_le_of_lt (hl ν (mem_insert _ _))) _ hv.small
    apply (belowIdeal a τ).subset_small ((belowIdeal a τ).union_small hm
      (ih (fun η hη => hl η (mem_insert_of_mem _ hη))))
    intro i hi
    exact (mem_insert_iff.mp hi).imp_left (fun he => hv.fiber hr hp he)

theorem initial_generator (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic τ).Finite) : Generates a τ {i | a i ≤ τ} := by
  obtain ⟨B,hg⟩ := closed_generators_for hr hp (fun _ : PUnit.{u+1} => τ)
  have hv := (hg PUnit.unit).1
  apply hv.replace
  · exact (belowIdeal a _).subset_small (belowIdeal a _).empty_small
      (fun _ hi => hi.2 (hv.le hr hi.1))
  exact (belowIdeal a _).subset_small
    (finite_values_small hr hp hl (fun _ hν => Order.lt_succ_of_le hν.2))
    fun _ hi => ⟨mem_range_self _,hi⟩

/-- Restriction to a co-large part preserves a specified spectral
label as long as the discarded part is small at that very label. -/
theorem Possible.on_compl_small (h : Possible a τ)
    (hr : ∀ i, (a i).IsRegular) (hs : (belowIdeal a τ).Small (· ∈ Sᶜ)) :
    Possible (fun i : S => a i.val) τ := by
  obtain ⟨_,U,hu,ht⟩ := h
  exact (possible_restrict_iff hr _).mpr ⟨U,hu,
    fun h' => hu.not_small_and_compl_small (· ∈ S)
      ⟨h',positive_threshold a hu ht le_rfl _ hs⟩,ht⟩

/-- The upper and lower systems are built on disjoint supports.
This avoids a transitivity requirement between their labels. -/
theorem smooth_of_finite_initial (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic #X).Finite) (hb : ∀ x, Possible a (b x)) :
    ∃ B, SmoothOn a b B ∧ (∀ x y, b x = b y → B x = B y) ∧
      (∀ x i j, a i = a j → (i ∈ B x ↔ j ∈ B x)) ∧
      (∀ x, b x ≤ #X → B x = {i | a i ≤ b x}) ∧
      (∀ x, #X < b x → B x ⊆ {i | #X < a i}) := by
  let T := {i | #X < a i}
  let Y := {x | #X < b x}
  let c (i : T) := a i.val
  let d (x : Y) := b x.val
  have hs (x : Y) : (belowIdeal a (d x)).Small (· ∈ Tᶜ) := by
    apply (belowIdeal a _).subset_small
      (finite_values_small hr hp hl (fun _ hν => hν.2.trans_lt x.property))
    exact fun _ hi => ⟨mem_range_self _,Set.mem_Iic.mpr (le_of_not_gt hi)⟩
  have hc (x : Y) : Possible c (d x) :=
    (hb x.val).on_compl_small hr (hs x)
  obtain ⟨C,hg,he,hm⟩ := smooth_generators_for (fun i : T => hr i.val)
    (fun i => (mk_set_le T).trans_lt (hp i.val))
    (fun i => (mk_set_le Y).trans_lt i.property) hc
  let B (x) : Set I := if hx : #X < b x then Subtype.val '' C ⟨x,hx⟩
    else {i | a i ≤ b x}
  have hlow (x) (hx : b x ≤ #X) : B x = {i | a i ≤ b x} := dif_neg hx.not_gt
  have hhigh (x) (hx : #X < b x) : B x = Subtype.val '' C ⟨x,hx⟩ := dif_pos hx
  have hmem (x) (hx : #X < b x) : B x ⊆ T := by
    rw [hhigh x hx]
    rintro _ ⟨i,_,rfl⟩
    exact i.property
  refine ⟨B,⟨?_,?_⟩,?_,?_,hlow,hmem⟩
  · intro x
    rcases le_or_gt (b x) #X with hx | hx
    · rw [hlow x hx]
      exact initial_generator hr hp (hl.subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr hx)))
    rw [hhigh x hx]
    exact Generates.extend_support hr hp (hg.generates ⟨x,hx⟩) (hs ⟨x,hx⟩)
  · intro x y i hi hiy
    rcases le_or_gt (b x) #X with hx | hx
    · rw [hlow x hx] at hi ⊢
      have hy : b y ≤ b x := hiy ▸ (show a i ≤ b x from hi)
      rw [hlow y (hy.trans hx)]
      exact fun _ hj => le_trans hj hy
    have hy : #X < b y := (show #X < a i from hmem x hx hi).trans_eq hiy
    rw [hhigh x hx] at hi ⊢
    rw [hhigh y hy]
    obtain ⟨k,hk,rfl⟩ := hi
    exact image_mono (hg.transitive ⟨x,hx⟩ ⟨y,hy⟩ k hk hiy)
  · intro x y hxy
    rcases le_or_gt (b x) #X with hx | hx
    · rw [hlow x hx,hlow y (hxy.ge.trans hx),hxy]
    rw [hhigh x hx,hhigh y (hx.trans_eq hxy)]
    exact congrArg (image Subtype.val) (he ⟨x,hx⟩ ⟨y,hx.trans_eq hxy⟩ hxy)
  intro x i j hij
  rcases le_or_gt (b x) #X with hx | hx
  · simp only [hlow x hx,mem_setOf_eq,hij]
  rw [hhigh x hx]
  have sat (i j : I) (e : a i = a j) (h : i ∈ Subtype.val '' C ⟨x,hx⟩) :
      j ∈ Subtype.val '' C ⟨x,hx⟩ := by
    obtain ⟨k,hk,rfl⟩ := h
    let l : T := ⟨j,(show #X < a k.val from k.property).trans_eq e⟩
    exact ⟨l,(hm ⟨x,hx⟩ k l e).mp hk,rfl⟩
  exact ⟨sat i j hij,sat j i hij.symm⟩

/-- No gap is needed at the endpoint |X| = min(a). -/
theorem smooth_endpoint (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hx : ∀ i, #X ≤ a i) (hb : ∀ x, Possible a (b x)) :
    ∃ B, SmoothOn a b B ∧ (∀ x y, b x = b y → B x = B y) ∧
      ∀ x i j, a i = a j → (i ∈ B x ↔ j ∈ B x) := by
  have hl : (range a ∩ Iic #X).Finite := by
    apply (Set.finite_singleton #X).subset
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact mem_singleton_iff.mpr (le_antisymm hi (hx i))
  obtain ⟨B,h,he,hm,_⟩ := smooth_of_finite_initial hr hp hl hb
  exact ⟨B,h,he,hm⟩

/-- The label set lives one universe above the coordinate type.
Use its actual size, not the size of an enumeration with repetitions. -/
theorem smooth_spectral_set (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {Λ : Set Cardinal.{u}} (hle : #Λ ≤ Cardinal.lift.{u+1,u} σ)
    (hl : (range a ∩ Iic σ).Finite) (hb : ∀ τ ∈ Λ, Possible a τ) :
    ∃ B : Λ → Set I, (∀ x, Generates a x.val (B x)) ∧
      (∀ x y i, i ∈ B x → a i = y.val → B y ⊆ B x) ∧
      ∀ x i j, a i = a j → (i ∈ B x ↔ j ∈ B x) := by
  have hcard : Nonempty (Λ ↪ Point σ) := by
    rw [← lift_mk_le',show #(Point σ) = σ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact hle
  obtain ⟨e⟩ := hcard
  let p := Equiv.ofInjective e e.injective
  let b (x : range e) := (p.symm x).val
  have he : #(range e) ≤ σ := (mk_set_le (range e)).trans_eq (mk_ord_toType _)
  have hlow : (range a ∩ Iic #(range e)).Finite :=
    hl.subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr he))
  obtain ⟨C,hg,_,hm,_⟩ := smooth_of_finite_initial (b := b) hr hp hlow
    (fun x => hb _ (p.symm x).property)
  have eq (x : Λ) : b (p x) = x.val := congrArg Subtype.val (p.symm_apply_apply x)
  refine ⟨fun x => C (p x),fun x => ?_,fun x y i hi hy => ?_,fun x => hm (p x)⟩
  · rw [← eq x]
    exact hg.generates (p x)
  exact hg.transitive (p x) (p y) i hi (hy.trans (eq y).symm)

/-- Simultaneous transitivity on the entire spectrum **as labels on a**.
This uses only finiteness of the part of the range at most 2^|I|. It
does not assert that the entire spectrum can serve as a new progressive
product, or that the same generators are closed. -/
theorem smooth_full_spectrum (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hl : (range a ∩ Iic (2 ^ #I)).Finite) :
    ∃ B : {τ // Possible a τ} → Set I, (∀ x, Generates a x.val (B x)) ∧
      (∀ x y i, i ∈ B x → a i = y.val → B y ⊆ B x) ∧
      ∀ x i j, a i = a j → (i ∈ B x ↔ j ∈ B x) := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have h (x : {τ // Possible a τ}) : False := by
      obtain ⟨i,_⟩ := x.property.lower hr
      exact hi.false i
    exact ⟨fun _ => ∅,fun x => (h x).elim,fun x => (h x).elim,fun x => (h x).elim⟩
  | inr hi =>
    obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
    apply smooth_spectral_set (Λ := {τ | Possible a τ}) hr hp _ hl (fun _ h => h)
    rw [show {τ | Possible a τ} = range k from Set.ext hk]
    have he := mk_range_le_lift (f := k)
    rw [lift_id'.{u,u+1},mk_set] at he
    exact he

end InfinitaryCombinatorics.PCF
