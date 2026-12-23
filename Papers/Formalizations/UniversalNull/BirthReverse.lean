import Formalizations.UniversalNull.ForestProjection
import Formalizations.UniversalNull.QuotientTruth

/-! Reverse state at birth, using the product of the open forest forcing
with the positive elements of the given complete right factor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing

variable {Z T ι : Type*} [TopologicalSpace Z] [CompleteBooleanAlgebra T] [Fintype ι]
    {μ : Measure (ι → Input)}

abbrev Pair (Z T : Type*) [TopologicalSpace Z] [CompleteBooleanAlgebra T] :=
  {p : Set (World Z) × T // IsOpen p.1 ∧ p.1.Nonempty ∧ p.2 ≠ ⊥}

abbrev Algebra (Z T : Type*) [TopologicalSpace Z] [CompleteBooleanAlgebra T] :=
  Completion (Pair Z T)

abbrev OpenPart (Z : Type*) [TopologicalSpace Z] := {s : Set (World Z) // IsOpen s}

def base (μ : Measure (ι → Input)) (s : OpenPart Z) :=
  event (orderFilter Z μ) _ (s.property.measurableSet.preimage measurable_fst)

open Classical in
def rectangleValue (s : OpenPart Z) (t : T) : Algebra Z T :=
  if h : s.val.Nonempty ∧ t ≠ ⊥ then cone ⟨(s.val,t),s.property,h⟩ else ⊥

theorem rect_eq (p : Pair Z T) :
    rectangleValue ⟨p.val.1,p.property.1⟩ p.val.2 = cone p := by
  simp [rectangleValue,p.property.2]

theorem rect_le {s s' : OpenPart Z} {t t' : T} (a : s.val ⊆ s'.val) (b : t ≤ t') :
    rectangleValue s t ≤ rectangleValue s' t' := by
  classical
  unfold rectangleValue
  split
  · rename_i h
    rw [dite_eq_left (show s'.val.Nonempty ∧ t' ≠ ⊥ from
      ⟨h.1.mono a,fun e => h.2 (bot_unique (b.trans_eq e))⟩)]
    exact cone_mono ⟨a,b⟩
  exact bot_le

def projection (x : Algebra Z T) : T := ⨆ p : Pair Z T, ⨆ (_ : cone p ≤ x), p.val.2

theorem projection_le (x : Algebra Z T) :
    Disjoint x (rectangleValue (⟨univ,isOpen_univ⟩ : OpenPart Z) (projection x)ᶜ) := by
  classical
  rw [disjoint_iff]
  by_contra h
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ h
  have a : p.val.2 ≤ projection x := le_iSup₂_of_le p (le.trans inf_le_left) le_rfl
  have k := le.trans inf_le_right
  unfold rectangleValue at k
  split at k
  · have c := cone_compat.mp (show cone p ⊓ _ ≠ ⊥ from by
      rw [inf_eq_left.mpr k]; exact cone_pos _)
    obtain ⟨r,rp,rq⟩ := c
    exact r.property.2.2 (bot_unique (disjoint_compl_right (rp.2.trans a) rq.2))
  exact cone_pos p (bot_unique k)

variable (i : BoundedLatticeHom T (events (orderFilter Z μ)))

theorem reverse_state [CompactSpace Z] [Nonempty Z] [IsProbabilityMeasure μ]
    (pos : ∀ c, 0 < μ.real (rectangle c)) :
    ∃ s : BoundedLatticeHom (Algebra Z T) (events (orderFilter Z μ)),
      (∀ u t, base μ u ⊓ i t ≤ s (rectangleValue u t)) ∧
      ∀ x, s x ≤ i (projection x) := by
  classical
  letI := sectionBA (Z := Z) μ pos
  let f (p : OpenPart Z × T) := rectangleValue p.1 p.2
  let v (p : OpenPart Z × T) := base μ p.1 ⊓ i p.2
  have un : base μ (⟨univ,isOpen_univ⟩ : OpenPart Z) = ⊤ := rfl
  obtain ⟨s,h⟩ := extend_demands f v
    ⟨(⟨univ,isOpen_univ⟩,⊤),by simp [v,un]⟩ (by
      rintro ⟨u,t⟩ e
      change rectangleValue u t = ⊥ at e
      unfold rectangleValue at e
      split at e
      · exact (cone_pos _ e).elim
      rename_i no
      change base μ u ⊓ i t = ⊥
      by_cases ht : t = ⊥
      · simp [ht]
      have z := not_nonempty_iff_eq_empty.mp (fun h => no ⟨h,ht⟩)
      have b : base μ u = ⊥ := by
        apply le_bot_iff.mp
        change event (orderFilter Z μ) _ (u.property.measurableSet.preimage measurable_fst) ≤ event _ _ MeasurableSet.empty
        apply (event_le _).mpr
        exact Eventually.of_forall fun w hw => (show w.1 ∈ (∅ : Set (World Z)) from by rw [← z]; exact hw)
      simp [b]) (by
      rintro ⟨u,t⟩ ⟨w,d⟩
      refine ⟨(⟨u.val ∩ w.val,u.property.inter w.property⟩,t ⊓ d),le_inf
        (rect_le inter_subset_left inf_le_left) (rect_le inter_subset_right inf_le_right),?_⟩
      change base μ u ⊓ i t ⊓ (base μ w ⊓ i d) ≤ _ ⊓ i (t ⊓ d)
      rw [InfHomClass.map_inf,inf_inf_inf_comm]
      exact le_rfl)
  refine ⟨s,fun u t => h (u,t),fun x => ?_⟩
  have l := h (⟨univ,isOpen_univ⟩,(projection x)ᶜ)
  change base μ (⟨univ,isOpen_univ⟩ : OpenPart Z) ⊓ i (projection x)ᶜ ≤ _ at l
  rw [un,top_inf_eq,map_compl'] at l
  apply disjoint_compl_right_iff.mp
  apply Disjoint.mono_right l
  rw [disjoint_iff,← InfHomClass.map_inf,disjoint_iff.mp (projection_le x)]
  exact map_bot s

def pull (g : Move) (u : OpenPart Z) : OpenPart Z :=
  ⟨(fun x => g • x) ⁻¹' u.val,u.property.preimage (continuous_move g)⟩

def movePair (g : Move) : Pair Z T ≃o Pair Z T where
  toFun p := ⟨((fun x => g • x) ⁻¹' p.val.1,p.val.2),
    p.property.1.preimage (continuous_move g),by
      obtain ⟨x,h⟩ := p.property.2.1
      exact ⟨g⁻¹ • x,by simpa using h⟩,p.property.2.2⟩
  invFun p := ⟨((fun x => g⁻¹ • x) ⁻¹' p.val.1,p.val.2),
    p.property.1.preimage (continuous_move g⁻¹),by
      obtain ⟨x,h⟩ := p.property.2.1
      exact ⟨g • x,by simpa using h⟩,p.property.2.2⟩
  left_inv p := Subtype.ext (Prod.ext (by ext; simp) rfl)
  right_inv p := Subtype.ext (Prod.ext (by ext; simp) rfl)
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      refine ⟨fun x hx => ?_,h.2⟩
      have k : g • (g⁻¹ • x) ∈ q.val.1 :=
        h.1 (show g • (g⁻¹ • x) ∈ p.val.1 by simpa using hx)
      simpa using k
    exact fun h => ⟨preimage_mono h.1,h.2⟩

theorem projection_move (g : Move) (α : Algebra Z T ≃o Algebra Z T)
    (ha : ∀ p, α (cone p) = cone (movePair g p)) (x : Algebra Z T) :
    projection (α x) ≤ projection x := by
  apply iSup₂_le
  intro p hp
  obtain ⟨r,rfl⟩ := (movePair (Z := Z) (T := T) g).surjective p
  rw [← ha,α.le_iff_le] at hp
  exact le_iSup₂_of_le r hp le_rfl

variable [CompactSpace Z] [Nonempty Z] [IsProbabilityMeasure μ]
    (pos : ∀ c, 0 < μ.real (rectangle c))

theorem orbit_base (u : OpenPart Z) (hu : u.val.Nonempty) :
    letI := sectionBA (Z := Z) μ pos
    (⨆ g : Move, base μ (pull g u)) = ⊤ := by
  letI := sectionBA (Z := Z) μ pos
  let V := ⋃ g : Move, (pull g u).val
  have op : IsOpen V := isOpen_iUnion fun g => (pull g u).property
  have ne : V.Nonempty := by
    obtain ⟨x,hx⟩ := hu
    exact ⟨x,mem_iUnion.mpr ⟨1,show (1 : Move) • x ∈ u.val by simpa using hx⟩⟩
  have good : ∀ᶠ x in residual (World Z), x ∈ V := by
    apply fixed_base op.measurableSet
    · intro g
      apply Eventually.of_forall
      intro x
      simp only [V,mem_iUnion,pull,mem_preimage]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k*g,by simpa [mul_smul] using hk⟩
      rintro ⟨k,hk⟩
      exact ⟨k*g⁻¹,by simpa [mul_smul] using hk⟩
    intro bad
    obtain ⟨_,h,k⟩ := (dense_of_mem_residual bad).inter_open_nonempty _ op ne
    exact k h
  apply top_unique
  generalize h : (⨆ g : Move, base μ (pull g u)) = y
  obtain ⟨E,me,rfl⟩ := event_rep _ y
  have each (g) := (le_iSup (fun k => base μ (pull k u)) g).trans_eq h
  have a (g) := eventually_curry_iff.mp ((event_le _).mp (each g))
  change event (orderFilter Z μ) _ MeasurableSet.univ ≤ event _ E me
  rw [event_le,eventually_curry_iff]
  filter_upwards [good,eventually_countable_forall.mpr a] with x hx all
  obtain ⟨g,hg⟩ := mem_iUnion.mp hx
  exact (all g).mono fun _ h _ => h hg

open scoped ENNReal

theorem birth_support :
    letI := sectionBA (Z := Z) μ pos
    ∀ j : CompleteLatticeHom T (events (orderFilter Z μ)),
    ∃ s : BoundedLatticeHom (Algebra Z T) (events (orderFilter Z μ)),
    ∃ α : Move → Algebra Z T ≃o Algebra Z T,
      (∀ g p, α g (cone p) = cone (movePair g p)) ∧
      (∀ u t, base μ u ⊓ j t ≤ s (rectangleValue u t)) ∧
      ∀ x, (⨆ g, s (α g x)) = j (projection x) := by
  letI := sectionBA (Z := Z) μ pos
  intro j
  obtain ⟨s,lower,upper⟩ := reverse_state (μ := μ)
    (show BoundedLatticeHom T (events (orderFilter Z μ)) from j) pos
  choose α ha using fun g => lift_cones (movePair (Z := Z) (T := T) g)
  refine ⟨s,α,ha,lower,fun x => le_antisymm (iSup_le fun g => ?_) ?_⟩
  · have mono : Monotone j := fun _ _ h =>
      inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr h])
    exact (upper _).trans (mono (projection_move g _ (ha g) x))
  simp only [projection,_root_.map_iSup]
  apply iSup₂_le
  intro p hp
  let u : OpenPart Z := ⟨p.val.1,p.property.1⟩
  calc
    j p.val.2 = (⨆ g, base μ (pull g u)) ⊓ j p.val.2 := by
      rw [orbit_base pos u p.property.2.1,top_inf_eq]
    _ ≤ _ := by
      rw [iSup_inf_eq]
      apply iSup_mono
      intro g
      apply (lower (pull g u) p.val.2).trans
      have le : cone (movePair g p) ≤ α g x := by rw [← ha]; exact (α g).monotone hp
      rw [← rect_eq (movePair g p)] at le
      change rectangleValue (pull g u) p.val.2 ≤ α g x at le
      exact inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr le])

variable {P : Type*} [Preorder P] [Nonempty P]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

/-- The mixed reverse state sees precisely the projected support,
with the sampling embedding specified on every old product condition. -/
theorem reverse_forest :
    letI := sectionBA (Z := SpaceOf P) (inputs b a ι) (rectangle_pos b a hb ha)
    ∃ j : CompleteLatticeHom (Completion (ι → P)) (Full b a (SpaceOf P) ι),
      Function.Injective j ∧ (∀ t, j (cone t) = sampleVal b a (conditionRows t).val) ∧
      (∀ x, x ∈ range j ↔ fixedEvent b a hb ha x) ∧
      ∃ p : Point (Full b a (SpaceOf P) ι) → Algebra (SpaceOf P) (Completion (ι → P)) → ℝ≥0∞,
        (∀ x, Charge (p x)) ∧ ∀ v, localTruth (fun x => x (j (projection v)) ↔ 0 < p x v) := by
  letI := sectionBA (Z := SpaceOf P) (inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨e,f,_,inj,_,_,samp,fix,_⟩ := forest_column (P := P) (ι := ι) b a hb ha
  let j := (show CompleteLatticeHom (Completion (Step (SpaceOf P) (inputs b a ι))) (Full b a (SpaceOf P) ι) from e).comp f
  refine ⟨j,e.injective.comp inj,samp,fun x => ?_,?_⟩
  · rw [← e.apply_symm_apply x,← fix]
    rw [e.apply_symm_apply]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,(e.symm_apply_apply (f v)).symm⟩
    rintro ⟨v,h⟩
    exact ⟨v,by change e (f v) = x; rw [h,e.apply_symm_apply]⟩
  obtain ⟨s,α,_,_,support⟩ := birth_support (rectangle_pos b a hb ha) j
  let F : Move → BoundedLatticeHom (Algebra (SpaceOf P) (Completion (ι → P)))
      (Full b a (SpaceOf P) ι) := fun g => s.comp (α g)
  exact mixed_truth F (fun v => j (projection v)) support

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
