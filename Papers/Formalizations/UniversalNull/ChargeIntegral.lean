import Formalizations.UniversalNull.DirectedChargeExtension

/-! An integral on all nonnegative functions on Boolean ultrafilters.
Use finite splittings followed by one ultrafilter limit. This does not
assume that the input charge is countably additive. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open Filter Set
open scoped ENNReal Topology

variable {A : Type*} [BooleanAlgebra A]
abbrev Point (A : Type*) [BooleanAlgebra A] := BoundedLatticeHom A Prop
def traceSet (a : A) : Set (Point A) := {x | x a}
abbrev Integral (A : Type*) [BooleanAlgebra A] := (Point A → ℝ≥0∞) →+ ℝ≥0∞

theorem point_of_pos {a : A} (h : a ≠ ⊥) : ∃ x : Point A, x a := by
  obtain ⟨x,hx⟩ := extend_demands (fun _ : Unit => a) (fun _ => (⊤ : Prop))
    ⟨(),rfl⟩ (fun _ e => (h e).elim) (fun i j => ⟨(),by simp,by simp⟩)
  exact ⟨x,hx () trivial⟩

private theorem atom_integral {p : A → ℝ≥0∞} (hp : Charge p)
    {B : Type*} [BooleanAlgebra B] (f : A → B) (mf : Monotone f)
    (df : ∀ a b, Disjoint a b → Disjoint (f a) (f b)) (nz : ∀ a, f a = ⊥ → p a = 0) (a : A) :
    ∃ σ : Integral B, (∀ r, σ (fun _ => r) = r * p a) ∧
      (∀ r (f : Point B → ℝ≥0∞), σ (fun x => r * f x) = r * σ f) ∧
      ∀ b, a ≤ b ∨ a ≤ bᶜ → σ ((traceSet (f b)).indicator (fun _ => 1)) = p (a ⊓ b) := by
  by_cases ha : p a = 0
  · refine ⟨0,by simp [ha],by simp,fun b _ => ?_⟩
    exact (bot_unique ((hp.mono (inf_le_left (b := b))).trans_eq ha)).symm
  obtain ⟨x,hx⟩ := point_of_pos (fun e => ha (nz a e))
  let σ : Integral B := {
    toFun := fun f => f x * p a
    map_zero' := by simp
    map_add' := fun f g => add_mul _ _ _ }
  refine ⟨σ,fun _ => rfl,fun r f => mul_assoc _ _ _,?_⟩
  intro b hb
  change ((traceSet (f b)).indicator (fun _ => (1 : ℝ≥0∞)) x) * p a = _
  have yes (c : B) (h : f a ≤ c) : x c := by
    have e : x (f a) ⊓ x c = x (f a) := (x.map_inf' _ _).symm.trans (congrArg x (inf_eq_left.mpr h))
    exact (inf_eq_left.mp e) hx
  rcases hb with h|h
  · rw [indicator_of_mem (show x ∈ traceSet (f b) from yes _ (mf h)),one_mul,inf_eq_left.mpr h]
  have e := yes (f b)ᶜ (le_compl_iff_disjoint_right.mpr (df _ _ (le_compl_iff_disjoint_right.mp h)))
  rw [map_compl'] at e
  have d := disjoint_iff.mp (le_compl_iff_disjoint_right.mp h)
  rw [indicator_of_notMem (show x ∉ traceSet (f b) from e),zero_mul,d,hp.1]

private theorem finite_integral {p : A → ℝ≥0∞} (hp : Charge p)
    {B : Type*} [BooleanAlgebra B] (f : A → B) (mf : Monotone f)
    (df : ∀ a b, Disjoint a b → Disjoint (f a) (f b)) (nz : ∀ a, f a = ⊥ → p a = 0) (s : Finset A) (a : A) :
    ∃ σ : Integral B, (∀ r, σ (fun _ => r) = r * p a) ∧
      (∀ r (f : Point B → ℝ≥0∞), σ (fun x => r * f x) = r * σ f) ∧
      ∀ b, b ∈ s ∨ a ≤ b ∨ a ≤ bᶜ → σ ((traceSet (f b)).indicator (fun _ => 1)) = p (a ⊓ b) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    obtain ⟨σ,h,k,v⟩ := atom_integral hp f mf df nz a
    exact ⟨σ,h,k,fun b e => v b (e.resolve_left (Finset.notMem_empty _))⟩
  | @insert b s _ ih =>
    obtain ⟨σ,hσ,kσ,vσ⟩ := ih (a ⊓ b)
    obtain ⟨τ,hτ,kτ,vτ⟩ := ih (a ⊓ bᶜ)
    have split (z) : p (z ⊓ b) + p (z ⊓ bᶜ) = p z := by
      have d : z ⊓ b ⊓ (z ⊓ bᶜ) = ⊥ :=
        disjoint_iff.mp (disjoint_compl_right.mono inf_le_right inf_le_right)
      rw [← hp.2.2 _ _ d,sup_inf_inf_compl]
    refine ⟨σ+τ,?_,?_,?_⟩
    · intro r; rw [AddMonoidHom.add_apply,hσ,hτ,← mul_add,split]
    · intro r f; rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,kσ,kτ,mul_add]
    intro c hc
    have both : (c ∈ s ∨ a ⊓ b ≤ c ∨ a ⊓ b ≤ cᶜ) ∧
        (c ∈ s ∨ a ⊓ bᶜ ≤ c ∨ a ⊓ bᶜ ≤ cᶜ) := by
      rcases hc with h|h|h
      · rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨Or.inr (Or.inl inf_le_right),Or.inr (Or.inr inf_le_right)⟩
        exact ⟨Or.inl h,Or.inl h⟩
      · exact ⟨Or.inr (Or.inl (inf_le_left.trans h)),Or.inr (Or.inl (inf_le_left.trans h))⟩
      exact ⟨Or.inr (Or.inr (inf_le_left.trans h)),Or.inr (Or.inr (inf_le_left.trans h))⟩
    rw [AddMonoidHom.add_apply,vσ c both.1,vτ c both.2,inf_right_comm a b c,inf_right_comm a bᶜ c,split]

theorem Charge.integralAlong {p : A → ℝ≥0∞} (hp : Charge p)
    {B : Type*} [BooleanAlgebra B] (f : A → B) (mf : Monotone f)
    (df : ∀ a b, Disjoint a b → Disjoint (f a) (f b)) (nz : ∀ a, f a = ⊥ → p a = 0) :
    ∃ σ : Integral B, (∀ r, σ (fun _ => r) = r) ∧
      (∀ r, r ≠ ∞ → ∀ f : Point B → ℝ≥0∞, σ (fun x => r * f x) = r * σ f) ∧
      ∀ b, σ ((traceSet (f b)).indicator (fun _ => 1)) = p b := by
  classical
  choose v hv hom read using fun s : Finset A => finite_integral hp f mf df nz s ⊤
  let F := Ultrafilter.of (atTop : Filter (Finset A))
  let I := fun f : Point B → ℝ≥0∞ => (F.map fun s => v s f).lim
  have conv (f) : Tendsto (fun s => v s f) (F : Filter (Finset A)) (𝓝 (I f)) :=
    Ultrafilter.le_nhds_lim _
  let σ : Integral B := {
    toFun := I
    map_zero' := tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr fun s => (map_zero (v s)).symm)
    map_add' := fun f g => tendsto_nhds_unique (conv _)
      (((conv f).add (conv g)).congr fun s => (map_add (v s) f g).symm) }
  refine ⟨σ,?_,?_,?_⟩
  · intro r
    apply tendsto_nhds_unique (conv _)
    exact tendsto_const_nhds.congr fun s => by simp [hv,hp.2.1]
  · intro r hr f
    apply tendsto_nhds_unique (conv _)
    exact ((ENNReal.continuous_const_mul hr).continuousAt.tendsto.comp
      (conv f)).congr fun s => (hom s r f).symm
  intro b
  apply tendsto_nhds_unique (conv _)
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ s in (F : Filter (Finset A)), ({b} : Finset A) ≤ s from
    Ultrafilter.of_le _ (eventually_ge_atTop _)] with s hs
  exact (by simpa using (read s b (Or.inl (hs (Finset.mem_singleton_self b)))).symm)

theorem Charge.integral {p : A → ℝ≥0∞} (hp : Charge p) :
    ∃ σ : Integral A, (∀ r, σ (fun _ => r) = r) ∧
      (∀ r, r ≠ ∞ → ∀ f : Point A → ℝ≥0∞, σ (fun x => r * f x) = r * σ f) ∧
      ∀ b, σ ((traceSet b).indicator (fun _ => 1)) = p b := by
  exact hp.integralAlong id monotone_id (fun _ _ h => h) (by rintro _ rfl; exact hp.1)

/-- Extend across a quotient map that kills only null events. -/
theorem Charge.descend {B : Type*} [BooleanAlgebra B] {p : A → ℝ≥0∞} (hp : Charge p)
    (f : A → B) (mf : Monotone f) (df : ∀ a b, Disjoint a b → Disjoint (f a) (f b))
    (nz : ∀ a, f a = ⊥ → p a = 0) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ ∀ a, q (f a) = p a := by
  classical
  obtain ⟨σ,unit,_,read⟩ := hp.integralAlong f mf df nz
  let I (b : B) := (traceSet b).indicator (fun _ => (1 : ℝ≥0∞))
  refine ⟨fun b => σ (I b),⟨?_,?_,?_⟩,read⟩
  · have e : I ⊥ = fun _ => 0 := by funext x; simp [I,traceSet]
    simp only [e,unit]
  · have e : I ⊤ = fun _ => 1 := by funext x; simp [I,traceSet]
    simp only [e,unit]
  · intro b c d
    have e : I (b ⊔ c) = I b + I c := by
      funext x
      have no : ¬(x b ∧ x c) := by
        intro h
        have bot : x b ⊓ x c = ⊥ :=
          (x.map_inf' _ _).symm.trans ((congrArg x d).trans (map_bot _))
        exact (show x b ∧ x c ↔ False from Iff.of_eq bot).mp h
      by_cases a : x b
      · have k : ¬x c := fun h => no ⟨a,h⟩
        simp [I,traceSet,a,k]
      by_cases k : x c <;> simp [I,traceSet,a,k]
    simp only [e,map_add]

/-- Evaluation of clopen indicators gives a charge on the larger algebra.
There is no completeness assumption on the embedded algebra. -/
theorem Charge.extendAlong {B : Type*} [BooleanAlgebra B] {p : A → ℝ≥0∞} (hp : Charge p)
    (f : BoundedLatticeHom A B) (hf : Function.Injective f) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ ∀ a, q (f a) = p a := by
  exact hp.descend f (fun _ _ h => inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr h]))
    (fun x y h => disjoint_iff.mpr (by rw [← InfHomClass.map_inf,disjoint_iff.mp h]; exact map_bot f))
    (fun a e => by rw [hf (e.trans (map_bot f).symm),hp.1])

theorem Charge.extendDense {B : Type*} [BooleanAlgebra B] {p : A → ℝ≥0∞} (hp : Charge p)
    (f : BoundedLatticeHom A B) (hf : Function.Injective f)
    (strict : ∀ a, a ≠ ⊥ → 0 < p a)
    (dense : ∀ b : B, b ≠ ⊥ → ∃ a, a ≠ ⊥ ∧ f a ≤ b) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ (∀ a, q (f a) = p a) ∧ ∀ b, b ≠ ⊥ → 0 < q b := by
  obtain ⟨q,hq,eq⟩ := hp.extendAlong f hf
  refine ⟨q,hq,eq,fun b h => ?_⟩
  obtain ⟨a,ha,le⟩ := dense b h
  exact (strict a ha).trans_le ((eq a).ge.trans (hq.mono le))

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
