import Formalizations.UniversalNull.RegularSupport

/-! Extend a directed family of state names on a common final base.
The agreements are residual separately for every pair and every old value. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {X : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Type u} [CompleteBooleanAlgebra A]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {C : ι → Type*} [∀ i, CompleteBooleanAlgebra (C i)]

theorem readable_limit (f : ∀ i, BoundedLatticeHom (C i) A)
    (hf : ∀ i, Function.Injective (f i))
    (p : ∀ i, X → C i → ℝ≥0∞)
    (hp : ∀ i x, Charge (p i x)) (read : ∀ i a, Readable (fun x => p i x a))
    (agree : ∀ i j, i ≤ j → ∀ a, ∃ b, f j b = f i a ∧
      ∀ᶠ x in residual X, p j x b = p i x a) :
    ∃ q : X → A → ℝ≥0∞, (∀ x, Charge (q x)) ∧ (∀ a, Readable (fun x => q x a)) ∧
      ∀ i a, ∀ᶠ x in residual X, q x (f i a) = p i x a := by
  obtain ⟨U,fine,lift,fix⟩ := fine_filters X
  let v (x : X) (i : ι) (a : C i) := smooth U (fun y => p i y a) x
  have hv (x i) : Charge (v x i) := smooth_additive U fine (p i)
    (Eventually.of_forall fun y => (hp i y).1) (Eventually.of_forall fun y => (hp i y).2.1)
    (fun a b d => Eventually.of_forall fun y => (hp i y).2.2 _ _ d) x
  have ev (x : X) (i j : ι) (le : i ≤ j) (a : C i) :
      ∃ b, f j b = f i a ∧ v x j b = v x i a := by
    obtain ⟨b,e,k⟩ := agree i j le a
    exact ⟨b,e,tendsto_nhds_unique (smooth_tendsto U (fun y => p j y b) x)
      ((smooth_tendsto U (fun y => p i y a) x).congr'
        ((k.filter_mono (fine x)).mono fun _ h => h.symm))⟩
  choose w hw ew using fun x => charge_limit f hf (v x) (hv x) (ev x)
  obtain ⟨q,hq,rq,eq⟩ := regularize_charge w hw
  refine ⟨q,hq,rq,fun i a => ?_⟩
  have r : Readable (fun x => w x (f i a)) := by
    simp_rw [fun x => ew x i a]
    exact smooth_readable U lift _
  filter_upwards [eq _ r,smooth_eq U fix (read i a)] with x hx ex
  exact hx.trans ((ew x i a).trans ex)

variable {M : Type u} [CompleteBooleanAlgebra M]

theorem support_name (q : Point M → A → ℝ≥0∞)
    (hq : ∀ x, Charge (q x)) (read : ∀ a, Readable (fun x => q x a)) :
    ∃ R, StrictName R q := by
  choose e he using fun a => (read a).positive
  refine ⟨fun a => (stoneTruth M).symm (e a),hq,read,fun a => pos_stone.mp ?_⟩
  rw [OrderIso.apply_symm_apply]
  exact he a

theorem support_dense (f : CompleteLatticeHom M A)
    (D : Set M) (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (E : Set A) (span : ∀ x, x ≠ ⊥ → ∃ d ∈ E, d ≠ ⊥ ∧ d ≤ x)
    (base : ∀ t ∈ D, f tᶜ ∈ E)
    {q : Point M → A → ℝ≥0∞} (hq : ∀ x, Charge (q x))
    (read : ∀ a, Readable (fun x => q x a))
    (hit : ∀ a ∈ E, ∀ᶠ x in residual (Point M), 0 < q x a ↔ x (project f a)) :
    StrictName (project f) q := by
  obtain ⟨R,hR⟩ := support_name q hq read
  have eq (a) (ha : a ∈ E) : R a = project f a := by
    have ex := ((hR.support a).and (hit _ ha)).mono fun _ h => h.1.symm.trans h.2
    exact le_antisymm ((trace_residual_le _ _).mp (ex.mono fun _ h => h.mp))
      ((trace_residual_le _ _).mp (ex.mono fun _ h => h.mpr))
  have all (a) : R a = project f a := by
    apply le_antisymm
    · rw [← disjoint_compl_right_iff,disjoint_iff]
      by_contra ne
      obtain ⟨t,ht,n,l⟩ := dense _ ne
      have d : a ⊓ f t = ⊥ := by
        rw [inf_comm,← project_inf_eq_bot]
        exact bot_unique ((inf_le_inf (l.trans inf_le_right) le_rfl).trans
          (show (project f a)ᶜ ⊓ project f a = ⊥ by simp).le)
      have le : a ≤ f tᶜ := by
        rw [map_compl',le_compl_iff_disjoint_right,disjoint_iff]
        exact d
      have k := (hR.mono le).trans_eq (eq _ (base t ht))
      exact n (bot_unique (le_inf le_rfl ((l.trans inf_le_left).trans
        (k.trans ((Relative.proj_gc f).l_u_le _))) |>.trans inf_compl_eq_bot.le))
    apply (project_le f).mpr
    apply dense_below E span
    intro d hd le
    exact (project_le f).mp ((eq d hd).ge.trans (hR.mono le))
  rwa [← funext all]


theorem strict_name_limit {N : ι → Type u} [∀ i, CompleteBooleanAlgebra (N i)]
    {H : ι → Type u} [∀ i, CompleteBooleanAlgebra (H i)]
    (f : CompleteLatticeHom M A) (e : ∀ i, CompleteLatticeHom (N i) (H i))
    (l : ∀ i, CompleteLatticeHom (N i) M) (k : ∀ i, CompleteLatticeHom (H i) A)
    (inj : ∀ i, Function.Injective (k i))
    (comm : ∀ i t, f (l i t) = k i (e i t))
    (correct : ∀ i a, project f (k i a) = l i (project (e i) a))
    (dm : ∀ x : M, x ≠ ⊥ → ∃ i t, l i t ≠ ⊥ ∧ l i t ≤ x)
    (da : ∀ x : A, x ≠ ⊥ → ∃ i a, k i a ≠ ⊥ ∧ k i a ≤ x)
    (p : ∀ i, Point (N i) → H i → ℝ≥0∞) (hp : ∀ i, StrictName (project (e i)) (p i))
    (agree : ∀ i j, i ≤ j → ∀ a, ∃ b, k j b = k i a ∧
      ∀ᶠ x in residual (Point M), p j (stonePull (l j).toBoundedLatticeHom x) b =
        p i (stonePull (l i).toBoundedLatticeHom x) a) :
    ∃ q, StrictName (project f) q ∧ ∀ i a, ∀ᶠ x in residual (Point M),
      q x (k i a) = p i (stonePull (l i).toBoundedLatticeHom x) a := by
  obtain ⟨q,hq,rq,eq⟩ := readable_limit (fun i => (k i).toBoundedLatticeHom) inj
    (fun i x => p i (stonePull (l i).toBoundedLatticeHom x)) (fun i x => (hp i).charge _)
    (fun i a => readable_pull (l i).toBoundedLatticeHom _ (Relative.proj_gc (l i)) ((hp i).read a)) agree
  refine ⟨q,?_,eq⟩
  apply support_dense f {t | ∃ i, t ∈ range (l i)} _ {a | ∃ i, a ∈ range (k i)} _ _ hq rq
  · rintro _ ⟨i,a,rfl⟩
    have support := (residual_pull (l i).toBoundedLatticeHom _ (Relative.proj_gc (l i))).eventually
      ((hp i).support a)
    filter_upwards [eq i a,support] with x hx u
    rw [correct]
    change q x (k i a) = _ at hx
    rw [hx]
    exact u
  · intro x h
    obtain ⟨i,t,n,le⟩ := dm x h
    exact ⟨_,⟨i,t,rfl⟩,n,le⟩
  · intro x h
    obtain ⟨i,a,n,le⟩ := da x h
    exact ⟨_,⟨i,a,rfl⟩,n,le⟩
  rintro _ ⟨i,t,rfl⟩
  exact ⟨i,e i tᶜ,by rw [← comm,map_compl']⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
