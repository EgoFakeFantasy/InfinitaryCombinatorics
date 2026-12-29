import InfinitaryCombinatorics.PCF.Refinement

/-!
# Descending through cells at regular coordinates

Small cells stay fixed. A larger cell is filtered by strictly smaller
subsets. When its cofinality is at most ℵ₁, all these subsets fit into
a single family. Otherwise the coordinate selects a stage of the filtration.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u

variable {X Y : Type u} {κ : Cardinal.{u}}

private theorem cell_descent_at (size : #X ≤ κ) (big : ℵ₁ < κ) (Z : Set X) :
    ∃ ρ : Cardinal.{u}, ρ.IsRegular ∧ ℵ₁ < ρ ∧ ρ ≤ κ ∧
      ∃ C : Point ρ → Set (Set X), (∀ j, #(C j) ≤ ℵ₁) ∧
        (∀ j, ∀ U ∈ C j, U ⊆ Z ∧ (#Z ≤ ℵ₁ → U = Z) ∧ (ℵ₁ < #Z → #U < #Z)) ∧
        ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ U ∈ C j, x ∈ U := by
  let d := Order.succ (ℵ₁ : Cardinal.{u})
  have reg : d.IsRegular := isRegular_succ aleph0_lt_aleph_one.le
  have large : ℵ₁ < d := Order.lt_succ _
  have bound : d ≤ κ := Order.succ_le_iff.mpr big
  obtain ⟨p⟩ : Nonempty (Point d) := Ordinal.nonempty_toType_iff.mpr reg.ord_pos.ne'
  have one (U : Set X) : #({U} : Set (Set X)) ≤ ℵ₁ := by
    rw [mk_singleton]
    exact (one_lt_aleph0.trans aleph0_lt_aleph_one).le
  rcases le_or_gt #Z ℵ₁ with small | wide
  · refine ⟨d,reg,large,bound,fun _ => {Z},fun _ => one Z,?_,?_⟩
    · intro j U hu
      obtain rfl : U = Z := hu
      exact ⟨Subset.rfl,fun _ => rfl,fun h => (h.not_ge small).elim⟩
    exact fun x hx => ⟨p,fun _ _ => ⟨Z,mem_singleton _,hx⟩⟩
  let ρ := (#Z).ord.cof
  have inf : ℵ₀ ≤ #Z := (aleph0_lt_aleph_one.trans wide).le
  obtain ⟨P,thin,cover⟩ := cell_filtration Z inf ρ rfl
  let Q (i : Point ρ) := P i ∩ Z
  have step (i) : Q i ⊆ Z ∧ (#Z ≤ ℵ₁ → Q i = Z) ∧ (ℵ₁ < #Z → #(Q i) < #Z) :=
    ⟨inter_subset_right,fun h => (wide.not_ge h).elim,
      fun _ => (mk_le_mk_of_subset inter_subset_left).trans_lt (thin i)⟩
  rcases le_or_gt ρ ℵ₁ with low | high
  · refine ⟨d,reg,large,bound,fun _ => range Q,
      fun _ => mk_range_le.trans ((mk_ord_toType ρ).trans_le low),?_,?_⟩
    · rintro _ _ ⟨i,rfl⟩
      exact step i
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨p,fun _ _ => ⟨Q i,mem_range_self i,hi i le_rfl,hx⟩⟩
  have regular : ρ.IsRegular := isRegular_cof (Cardinal.isSuccLimit_ord inf)
  have upper : ρ ≤ κ := (Ordinal.cof_ord_le _).trans ((mk_set_le Z).trans size)
  refine ⟨ρ,regular,high,upper,fun j => {Q j},fun j => one (Q j),?_,?_⟩
  · intro j U hu
    obtain rfl : U = Q j := hu
    exact step j
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact ⟨i,fun j hj => ⟨Q j,mem_singleton _,hi j hj,hx⟩⟩

/-- Choose a regular coordinate and a family of children for every cell
of X. A point of a cell belongs to some child at every sufficiently late stage. -/
theorem cell_descent (size : #X ≤ κ) (big : ℵ₁ < κ) :
    ∃ a : Set X → Cardinal.{u}, (∀ Z, (a Z).IsRegular) ∧
      (∀ Z, ℵ₁ < a Z) ∧ (∀ Z, a Z ≤ κ) ∧
      ∃ children : ∀ Z : Set X, Point (a Z) → Set (Set X),
        (∀ Z j, #(children Z j) ≤ ℵ₁) ∧
        (∀ Z j, ∀ U ∈ children Z j,
          U ⊆ Z ∧ (#Z ≤ ℵ₁ → U = Z) ∧ (ℵ₁ < #Z → #U < #Z)) ∧
        ∀ Z, ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ U ∈ children Z j, x ∈ U := by
  choose a reg large bound data using cell_descent_at size big
  choose children width shrink cover using data
  exact ⟨a,reg,large,bound,children,width,shrink,cover⟩

/-- Repeated cells share a coordinate. Bound all requested stages in
each fiber at once, using regularity and the cardinality of the index set. -/
theorem cell_descent_bound {a : Set X → Cardinal.{u}}
    {children : ∀ Z : Set X, Point (a Z) → Set (Set X)}
    (reg : ∀ Z, (a Z).IsRegular) (large : ∀ Z, ℵ₁ < a Z)
    (cover : ∀ Z, ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ U ∈ children Z j, x ∈ U)
    (size : #Y ≤ ℵ₁) (e : Y → Set X) (x : Y → X) (mem : ∀ i, x i ∈ e i) :
    ∃ seed : Section a, ∀ c : Section a, (∀ Z, seed Z < c Z) →
      ∃ e' : Y → Set X, ∀ i, x i ∈ e' i ∧ e' i ∈ children (e i) (c (e i)) := by
  choose v hv using fun i => cover (e i) (x i) (mem i)
  have bound (Z : Set X) :
      ∃ b : Point (a Z), ∀ (i : Y) (hi : e i = Z), (hi ▸ v i) < b := by
    let f : {i : Y // e i = Z} → Point (a Z) := fun i => i.property ▸ v i.val
    obtain ⟨b,hb⟩ := strict_bound (reg Z) ((mk_subtype_le _).trans_lt (size.trans_lt (large Z))) f
    exact ⟨b,fun i hi => hb ⟨i,hi⟩⟩
  choose seed hs using bound
  refine ⟨seed,fun c later => ?_⟩
  have pick (i : Y) : ∃ U ∈ children (e i) (c (e i)), x i ∈ U :=
    hv i _ ((hs (e i) i rfl).trans (later (e i))).le
  choose e' hm hx using pick
  exact ⟨e',fun i => ⟨hx i,hm i⟩⟩

end InfinitaryCombinatorics.PCF
