import Formalizations.UniversalNull.RegularSupport
import Formalizations.UniversalNull.StateComposition

/-! Countably many possible states over a common base. Each state only
needs its own Boolean upper support. No uniform null set is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {U A B : Type u} [CompleteBooleanAlgebra U] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B] (f : CompleteLatticeHom U A) (j : CompleteLatticeHom U B)

theorem orbit_projection {G : Type*} [Group G] (α : G → A ≃o A)
    (unit : ∀ a, α 1 a = a) (mul : ∀ g h a, α g (α h a) = α (g*h) a)
    (fixed : ∀ a, a ∈ range f ↔ ∀ g, α g a = a) (a : A) :
    (⨆ g, α g a) = f (project f a) := by
  have mem : (⨆ g, α g a) ∈ range f := by
    apply (fixed _).mpr
    intro g
    rw [_root_.map_iSup]
    simp_rw [mul]
    exact (Equiv.mulLeft g).surjective.iSup_comp (fun h => α h a)
  apply le_antisymm
  · exact iSup_le fun g => ((α g).monotone ((project_le f).mp le_rfl)).trans_eq
      ((fixed _).mp (mem_range_self _) g)
  obtain ⟨u,hu⟩ := mem
  have le : a ≤ f u := (unit a).ge.trans ((le_iSup (fun g => α g a) 1).trans_eq hu.symm)
  exact (OrderHomClass.mono f ((project_le f).mpr le)).trans_eq hu

theorem StrictName.upper {r : B → A} {p : Point A → B → ℝ≥0∞} (h : StrictName r p)
    (pin : ∀ t, ∀ᶠ x in residual (Point A), x (f t) → p x (j t) = 1)
    (b : B) : r b ≤ f (project j b) := by
  let t := (project j b)ᶜ
  have d : j t ⊓ b = ⊥ := (project_inf_eq_bot j).mp (by simp [t])
  apply (trace_residual_le _ _).mp
  filter_upwards [h.support b,pin t] with x hx ex
  intro hit
  by_contra bad
  have ht : x (f t) := by simpa [t,map_compl'] using bad
  have z : p x b = 0 := by
    rw [← (h.charge x).full_cut (ex ht) b,inf_comm,d,(h.charge x).1]
  exact (hx.mpr hit).ne' z

theorem StrictName.average {M : Type u} [CompleteBooleanAlgebra M]
    {k : CompleteLatticeHom A M} {p : Point A → M → ℝ≥0∞}
    {r : B → M} {q : Point M → B → ℝ≥0∞}
    (h : StrictName (project k) p) (g : StrictName r q) :
    ∃ z, StrictName (fun b => project k (r b)) z := by
  obtain ⟨I⟩ := h.integral
  obtain ⟨w,hw,cw,_⟩ := g.realize
  refine ⟨fun x b => I.op x (fun y => w y b),
    fun x => average_charge (I.op x) (I.unit x) w hw.charge,
    fun b => ⟨_,(I.cont (fun y => w y b)).measurable,EventuallyEq.rfl⟩,fun b => ?_⟩
  exact I.support h (cw b) (fun y => ((hw.charge y).mono le_top).trans_eq
    (hw.charge y).2.1) (hw.support b)

variable {I G : Type*} [Countable I] [Nonempty I] [Countable G] [Nonempty G]

theorem family_orbit (α : G → A ≃o A)
    (sat : ∀ a, (⨆ g, α g a) = f (project f a))
    (r : I → B → A) (p : I → Point A → B → ℝ≥0∞)
    (h : ∀ i, StrictName (r i) (p i))
    (up : ∀ i b, r i b ≤ f (project j b))
    (hit : ∀ b : B, b ≠ ⊥ → ∃ i, r i b ≠ ⊥) :
    ∃ q, StrictName (Relative.foot j f) q := by
  let e (b : B) := ⨆ i, r i b
  obtain ⟨v,hv⟩ := strict_mixture r p h e (fun _ => rfl)
  have upper (b : B) : project f (e b) ≤ project j b :=
    (project_le f).mpr (iSup_le fun i => up i b)
  apply StrictName.orbit f j hv α sat
  intro b
  refine le_antisymm (upper b) ?_
  rw [← disjoint_compl_right_iff,disjoint_iff,inf_comm,project_inf_eq_bot j]
  let t := (project f (e b))ᶜ
  by_contra ne
  obtain ⟨i,hi⟩ := hit _ ne
  have lo : e (j t ⊓ b) ≤ f t := (project_le f).mp
    ((upper _).trans ((project_le j).mpr inf_le_left))
  have bad : f t ⊓ e b = ⊥ := (project_inf_eq_bot f).mp (by simp [t])
  exact hi (bot_unique ((le_iSup (fun l => r l (j t ⊓ b)) i).trans
    ((le_inf lo (hv.mono inf_le_right)).trans_eq bad)))

theorem reverse_orbit (α : G → A ≃o A)
    (sat : ∀ a, (⨆ g, α g a) = f (project f a))
    (β : I → B ≃o B) (fix : ∀ i t, β i (j t) = j t)
    {r : B → A} {p : Point A → B → ℝ≥0∞} (h : StrictName r p)
    (pin : ∀ t, ∀ᶠ x in residual (Point A), x (f t) → p x (j t) = 1)
    (hit : ∀ b, b ≠ ⊥ → ∃ i, r (β i b) ≠ ⊥) :
    ∃ q, StrictName (Relative.foot j f) q := by
  have g (i : I) : StrictName (fun b => r (β i b)) (fun x b => p x (β i b)) :=
    ⟨fun x => (h.charge x).pull (show BoundedLatticeHom B B from β i),
      fun b => h.read _,fun b => h.support _⟩
  apply family_orbit f j α sat _ _ g _ hit
  exact fun i => StrictName.upper f j (g i) (fun t => by simpa only [fix] using pin t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
