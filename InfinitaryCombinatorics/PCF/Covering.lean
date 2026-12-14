import InfinitaryCombinatorics.PCF.GammaRepresentation

/-! Coverings and the descent argument of Eisworth, §2–3. We keep
families of cells, retaining just the shrinking pieces. A point follows
a cell of least size among the reachable cells containing it. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y : Type u} {κ θ σ M : Cardinal.{u}}

/-- Upper bound on cov(|X|, κ⁺, θ⁺, σ). -/
def CoverBound (X : Type u) (κ θ σ M : Cardinal.{u}) :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
    ∀ S : Set X, #S ≤ θ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ S ⊆ ⋃₀ F

theorem sUnion_size {P : Set (Set X)} (hk : ℵ₀ ≤ κ) (hp : #P ≤ κ)
    (h : ∀ s ∈ P, #s ≤ κ) : #(⋃₀ P) ≤ κ := by
  rw [sUnion_eq_iUnion]
  exact union_size hk hp fun s => h s.val s.property

theorem CoverBound.base (h : CoverBound X κ θ σ M) (hk : ℵ₀ ≤ κ)
    (hl : κ < #X) (ht : 1 ≤ θ) : #X ≤ M := by
  obtain ⟨P,hp,hc,h⟩ := h
  have he : ⋃₀ P = Set.univ := eq_univ_of_forall fun x => by
    obtain ⟨F,hf,_,hs⟩ := h {x} (by simpa using ht)
    exact sUnion_mono hf (hs (mem_singleton _))
  have bound := sUnion_size (hk.trans (le_max_left κ M)) (hp.trans (le_max_right _ _))
    (fun s hs => (hc s hs).trans (le_max_left _ _))
  rw [he,mk_univ] at bound
  exact (le_max_iff.mp bound).resolve_left hl.not_ge

theorem close_small (hs : σ.IsRegular) (hu : ℵ₀ < σ) (x : Y) (next : Y → Set Y)
    (hn : ∀ y, #(next y) < σ) :
    ∃ A : Set Y, #A < σ ∧ x ∈ A ∧ ∀ y ∈ A, next y ⊆ A := by
  let level : ℕ → Set Y := Nat.rec {x} fun _ B => ⋃ y : B, next y.val
  have small (n : ℕ) : #↥(level n) < σ := by
    induction n with
    | zero => simpa [level] using one_lt_aleph0.trans hu
    | succ n ih =>
      exact (card_iUnion_lt_iff_forall_of_isRegular hs ih).mpr (fun y => hn y.val)
  refine ⟨⋃₀ range level,?_,mem_sUnion.mpr ⟨_,mem_range_self 0,mem_singleton x⟩,?_⟩
  · rw [sUnion_eq_iUnion]
    apply (card_iUnion_lt_iff_forall_of_isRegular hs
      ((le_aleph0_iff_set_countable.mpr (countable_range level)).trans_lt hu)).mpr
    rintro ⟨_,n,rfl⟩
    exact small n
  · rintro y hy z hz
    obtain ⟨_,⟨n,rfl⟩,h⟩ := mem_sUnion.mp hy
    exact mem_sUnion.mpr ⟨_,mem_range_self (n+1),
      (show z ∈ ⋃ t : level n, next t.val from mem_iUnion.mpr ⟨⟨y,h⟩,hz⟩)⟩

abbrev Cells (X : Type u) (κ : Cardinal.{u}) := {P : Set (Set X) // #P ≤ κ}

def Reduces (T : Set X) (P : Cells X κ) (D : Set (Cells X κ)) : Prop :=
  ∀ x ∈ T, ∀ C ∈ P.val, x ∈ C → κ < #C → (∀ B ∈ P.val, x ∈ B → #C ≤ #B) →
    ∃ Q ∈ D, ∃ B ∈ Q.val, x ∈ B ∧ #B < #C

/-! Cells and lists are separate: the indexing type of a list and
its notion of a negligible exception may vary with the request. -/
section Lists
variable {T : Type u} {Z : T → Type u} {J : ∀ t, Ideal (Z t)} {v : ∀ t, Z t → X}

/-- A single small-block family covering each requested list modulo
the ideal attached to that list. -/
def ListCoverBound {T : Type u} {Z : T → Type u} (J : ∀ t, Ideal (Z t))
    (v : ∀ t, Z t → X) (κ σ M : Cardinal.{u}) : Prop :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
    ∀ t, ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ (J t).Eventually fun z => v t z ∈ ⋃₀ F

def ShrinksAt (x : X) (P : Cells X κ) (D : Set (Cells X κ)) : Prop :=
  ∀ C ∈ P.val, x ∈ C → κ < #C → (∀ B ∈ P.val, x ∈ B → #C ≤ #B) →
    ∃ Q ∈ D, ∃ B ∈ Q.val, x ∈ B ∧ #B < #C

theorem listCover_of_reductions (hk : ℵ₀ ≤ κ) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hm : ℵ₀ ≤ M) (hc : ∀ t, SetIdeal.CompleteBelow (J t) σ)
    (step : ∀ P : Cells X κ, ∃ D : Set (Cells X κ), #D ≤ M ∧
      ∀ t, ∃ E ⊆ D, #E < σ ∧ (J t).Eventually fun z => ShrinksAt (v t z) P E) :
    ListCoverBound J v κ σ M := by
  classical
  choose next hn red using step
  let root : Cells X κ := ⟨{Set.univ},by simpa using one_lt_aleph0.le.trans hk⟩
  obtain ⟨A,hA,h0,ha⟩ := close_small (isRegular_succ hm) (hm.trans_lt (Order.lt_succ _))
    root next (fun p => Order.lt_succ_iff.mpr (hn p))
  let out (P : Cells X κ) := ⋃₀ {s ∈ P.val | #s ≤ κ}
  refine ⟨out '' A,mk_image_le.trans (Order.lt_succ_iff.mp hA),?_,fun t => ?_⟩
  · rintro _ ⟨P,_,rfl⟩
    exact sUnion_size hk ((mk_le_mk_of_subset (sep_subset _ _)).trans P.property)
      (fun _ h => h.2)
  have chooseStep (P : A) : ∃ F : Set A, #F < σ ∧
      (J t).Eventually fun z => ShrinksAt (v t z) P.val (Subtype.val '' F) := by
    obtain ⟨E,he,hs',hr⟩ := red P.val t
    let e : E → A := fun q => ⟨q.val, ha _ P.property (he q.property)⟩
    refine ⟨range e,mk_range_le.trans_lt hs',?_⟩
    have eq : Subtype.val '' range e = E := by
      ext q
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact x.property
      · exact fun h => ⟨_,mem_range_self ⟨q,h⟩,rfl⟩
    rwa [eq]
  choose small hh hs' using chooseStep
  obtain ⟨G,hG,hroot,hg⟩ := close_small hs hu (⟨root,h0⟩ : A) small hh
  let f (z : A) := out z.val
  refine ⟨f '' G,?_,mk_image_le.trans_lt hG,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact mem_image_of_mem _ p.property
  -- No global bound on the union of the exceptions of the full tree
  -- is needed. Only the small subtree chosen for this list matters.
  have good : (J t).Eventually (fun z =>
      ∀ p ∈ G, ShrinksAt (v t z) p.val (Subtype.val '' small p)) := by
    apply (J t).subset_small (hc t hG
      (fun p : G => {z | ¬ ShrinksAt (v t z) p.val.val (Subtype.val '' small p.val)})
      (fun p => hs' p.val))
    intro z hz
    by_contra h
    exact hz fun p hp => Classical.byContradiction fun hn =>
      h (mem_iUnion.mpr ⟨⟨p,hp⟩,hn⟩)
  apply (J t).eventually_mono good
  intro z hz
  let x := v t z
  let ranks := {ρ : Cardinal.{u} | ∃ p ∈ G, ∃ C ∈ p.val.val, x ∈ C ∧ #C = ρ}
  obtain ⟨_,⟨p,hp,C,hC,hxC,rfl⟩,hmin⟩ := Cardinal.lt_wf.has_min ranks
    ⟨_,⟨root,h0⟩,hroot,Set.univ,rfl,mem_univ x,rfl⟩
  have hb : #C ≤ κ := by
    by_contra! hl
    obtain ⟨_,⟨q,hq,rfl⟩,B,hB,hxB,lt⟩ := hz p hp C hC hxC hl
      (fun B hb hx' => le_of_not_gt (hmin _ ⟨p,hp,B,hb,hx',rfl⟩))
    exact hmin _ ⟨q,hg _ hp hq,B,hB,hxB,rfl⟩ lt
  exact mem_sUnion.mpr ⟨_,mem_image_of_mem f hp,mem_sUnion.mpr ⟨C,⟨hC,hb⟩,hxC⟩⟩

end Lists

/-- Exact covering is the case of inclusions with no exceptions. -/
theorem listCover_exact (X : Type u) (κ θ σ M : Cardinal.{u}) :
    ListCoverBound (T := {T : Set X // #T ≤ θ}) (Z := fun T => T.val)
      (fun T => Ideal.emptyOnly T.val) (fun _ => Subtype.val) κ σ M ↔
    CoverBound X κ θ σ M := by
  constructor
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨P,hp,hc,fun T hT => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := h ⟨T,hT⟩
    exact ⟨F,hF,hf,fun x hx => not_not.mp (he ⟨x,hx⟩)⟩
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨P,hp,hc,fun T => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := h T.val T.property
    exact ⟨F,hF,hf,(Ideal.emptyOnly _).eventually_of_forall fun x => he x.property⟩

theorem complete_emptyOnly (Y : Type u) (σ : Cardinal.{u}) :
    SetIdeal.CompleteBelow (Ideal.emptyOnly Y) σ := by
  intro T _ f h y hy
  obtain ⟨t,ht⟩ := mem_iUnion.mp hy
  exact h t y ht

theorem cover_of_reductions (hk : ℵ₀ ≤ κ) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hm : ℵ₀ ≤ M)
    (step : ∀ P : Cells X κ, ∃ D : Set (Cells X κ), #D ≤ M ∧
      ∀ T : Set X, #T ≤ θ → ∃ E ⊆ D, #E < σ ∧ Reduces T P E) :
    CoverBound X κ θ σ M := by
  apply (listCover_exact X κ θ σ M).mp
  apply listCover_of_reductions hk hs hu hm (fun t => complete_emptyOnly _ _)
  intro P
  obtain ⟨D,hD,hr⟩ := step P
  refine ⟨D,hD,fun T => ?_⟩
  obtain ⟨E,hE,he,h⟩ := hr T.val T.property
  exact ⟨E,hE,he,(Ideal.emptyOnly _).eventually_of_forall fun z => h z.val z.property⟩

end InfinitaryCombinatorics.PCF
