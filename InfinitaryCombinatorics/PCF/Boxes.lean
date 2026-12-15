import InfinitaryCombinatorics.PCF.CoverCodes

/-! From coordinate covers to a cover by boxes on positive sets.
Each positive restriction separates all the rows. For a fixed small
target, only a small product of codes needs to be matched. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

theorem pi_size {B : I → Type u} (h : ∀ i, #(B i) ≤ κ) :
    #(∀ i, B i) ≤ κ ^ #I := by
  rw [mk_pi]
  exact (Cardinal.prod_le_prod _ (fun _ : I => κ) h).trans_eq (prod_const' _ _)

/-- Boxes on positive sets, with a separate bound for the codes
selected by each target. No regularity or strong limit is built in. -/
theorem box_cover_of_budget (hl : ℵ₀ ≤ #X) (hi : 2 ^ #I ≤ #X)
    (hk : ℵ₀ ≤ κ) (hr : 0 < ρ) (hu : ℵ₀ ≤ σ) (hpwr : 2 ^ #I < σ)
    (hpow : ∀ t : I → Cardinal.{u}, (∀ i, t i < ρ) →
      ∃ r, (∀ i, t i ≤ r) ∧ (r + 1) ^ #I < σ)
    (hs : Sparse J g #X) {d : X → Section a} (hd : Diverse J g d)
    (T : Set I) (ht : J.Eventually (· ∈ T))
    (hcov : ∀ i ∈ T, ∃ τ ≤ ρ, CoverBound (Iio (g i)) κ κ τ #(Iio (g i))) :
    CoverBound X (κ ^ #I) κ σ #X := by
  classical
  have codes (i : I) : ∃ P : Point (a i) → Set (Point (a i)), (∀ y, #(P y) ≤ κ) ∧
      ∀ S : Set X, #S ≤ κ → ∃ F : Set (Point (a i)), #F < ρ ∧
        ∀ x ∈ S, i ∈ T → d x i < g i → ∃ y ∈ F, y < g i ∧ d x i ∈ P y := by
    by_cases h : i ∈ T
    · obtain ⟨τ,hτ,hc⟩ := hcov i h
      obtain ⟨P,hp,he⟩ := cover_codes_strict hc
      refine ⟨P,hp,fun S hS => ?_⟩
      obtain ⟨F,hF,hh⟩ := he ((fun x => d x i) '' S) (mk_image_le.trans hS)
      exact ⟨F,hF.trans_le hτ,fun x hx _ => hh _ (mem_image_of_mem _ hx)⟩
    · exact ⟨fun _ => ∅,by simp,fun _ _ => ⟨∅,by simpa using hr,fun _ _ he => (h he).elim⟩⟩
  choose P hp he using codes
  let A := {s : Set I | ¬ J.Small (· ∈ s)}
  have ha : #A ≤ 2 ^ #I := (mk_set_le _).trans_eq mk_set
  let box (e : Section a) (s : A) := {x | ∀ i ∈ s.val, d x i ∈ P i (e i)}
  have size (e : Section a) (s : A) : #(box e s) ≤ κ ^ #I := by
    let f : box e s → ∀ i : s.val, ↥(P i.val (e i.val)) :=
      fun x i => ⟨d x.val i.val,x.property i.val i.property⟩
    have inj : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      by_contra hn
      apply s.property
      exact J.subset_small (hd.2 _ _ hn) (fun i h => congrArg Subtype.val
        (congrFun eq (⟨i,h⟩ : s.val)))
    exact (mk_le_of_injective inj).trans ((pi_size (fun i : s.val => hp i.val (e i.val))).trans
      (power_le_power_left (aleph0_pos.trans_le hk).ne' (mk_set_le _)))
  obtain ⟨D,hD,hd'⟩ := hs.matching
  refine ⟨⋃ z : D, range (box z.val),union_size hl hD
    (fun _ => mk_range_le.trans (ha.trans hi)),?_,?_⟩
  · intro C hC
    obtain ⟨z,w,rfl⟩ := mem_iUnion.mp hC
    exact size z.val w
  intro S hS
  choose F hF hcode using fun i => he i S hS
  obtain ⟨r,hr',hpow'⟩ := hpow _ hF
  let G (i) := insert (g i) (F i)
  let val (v : ∀ i, ↥(G i)) : Section a := fun i => (v i).val
  let U := {v | ModLT J (val v) g}
  have hU : #U ≤ (r + 1) ^ #I :=
    (mk_set_le _).trans (pi_size (fun i => mk_insert_le.trans (add_le_add (hr' i) le_rfl)))
  choose e ed em using fun v : U => hd' (val v.val) v.property
  refine ⟨⋃ v : U, range (box (e v)),?_,?_,?_⟩
  · intro C hC
    obtain ⟨v,hv⟩ := mem_iUnion.mp hC
    exact mem_iUnion.mpr ⟨⟨e v,ed v⟩,hv⟩
  · apply (mk_iUnion_le _).trans_lt
    exact mul_lt_of_lt hu (hU.trans_lt hpow')
      ((ciSup_le' (fun _ => mk_range_le.trans ha)).trans_lt hpwr)
  intro x hx
  let good (i) := i ∈ T ∧ d x i < g i
  have hg : J.Eventually good := J.eventually_and ht (hd.1 x)
  have pick (i) : ∃ y : G i, good i → y.val < g i ∧ d x i ∈ P i y.val := by
    by_cases h : good i
    · obtain ⟨y,hy,hlt,hy'⟩ := hcode i x hx h.1 h.2
      exact ⟨⟨y,Or.inr hy⟩,fun _ => ⟨hlt,hy'⟩⟩
    · exact ⟨⟨g i,Or.inl rfl⟩,fun he => (h he).elim⟩
  choose v hv using pick
  let u : U := ⟨v,J.eventually_mono hg (fun i h => (hv i h).1)⟩
  let W := {i | e u i = val v i ∧ good i}
  have hw : ¬ J.Small (· ∈ W) := by
    intro h
    apply em u
    apply J.subset_small (J.union_small h hg)
    intro i hi'
    by_cases hg' : good i
    · exact Or.inl ⟨hi',hg'⟩
    · exact Or.inr hg'
  apply mem_sUnion.mpr
  refine ⟨box (e u) ⟨W,hw⟩,mem_iUnion.mpr ⟨u,mem_range_self _⟩,fun i h => ?_⟩
  rw [h.1]
  exact (hv i h.2).2

theorem box_cover (hm : μ.IsStrongLimit) (hi : #I < μ) (hl : μ ≤ #X)
    (hk : ℵ₀ ≤ κ) (hσ : max ℵ₀ (max ((ρ + 1) ^ #I) (2 ^ #I)) < σ)
    (hs : Sparse J g #X) {d : X → Section a} (hd : Diverse J g d)
    (T : Set I) (ht : J.Eventually (· ∈ T))
    (hcov : ∀ i ∈ T, ∃ τ ≤ ρ, CoverBound (Iio (g i)) κ κ τ #(Iio (g i))) :
    CoverBound X (κ ^ #I) κ σ #X := by
  have hp := (le_max_right _ _).trans_lt hσ
  refine box_cover_of_budget (ρ := Order.succ ρ) (hm.aleph0_le.trans hl)
    ((hm.isStrongPrelimit hi).le.trans hl) hk (zero_le.trans_lt (Order.lt_succ ρ))
    ((le_max_left _ _).trans hσ.le) ((le_max_right _ _).trans_lt hp)
    (fun t ht => ⟨ρ,fun i => Order.lt_succ_iff.mp (ht i),(le_max_left _ _).trans_lt hp⟩)
    hs hd T ht ?_
  intro i hi
  obtain ⟨τ,hτ,hc⟩ := hcov i hi
  exact ⟨τ,hτ.trans (Order.lt_succ _).le,hc⟩

end InfinitaryCombinatorics.PCF
