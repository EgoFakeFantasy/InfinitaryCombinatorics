import Formalizations.UniversalNull.StoneMixture
import Formalizations.UniversalNull.TileProjection

/-! Turn pointwise conditional averages into a state name, preserving
all uniform bounds on clopens. Only the dense source tests are required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A B : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B]

theorem StrictName.mono {R : B → A} {q : Point A → B → ℝ≥0∞} (h : StrictName R q) :
    Monotone R := by
  intro a b le
  apply (trace_residual_le _ _).mp
  filter_upwards [h.support a,h.support b] with x ha hb
  exact fun k => hb.mp ((ha.mpr k).trans_le ((h.charge x).mono le))

theorem regular_support (p : Point A → B → ℝ≥0∞) (hp : ∀ x, Charge (p x)) :
    ∃ (R : B → A) (q : Point A → B → ℝ≥0∞), StrictName R q ∧
      (∀ b c, (∀ x : Point A, x c → p x b = 0) → c ⊓ R b = ⊥) ∧
      ∀ b c (r : ℝ≥0∞), 0 < r → (∀ x : Point A, x c → r ≤ p x b) → c ≤ R b := by
  obtain ⟨U,fine,lift,fix⟩ := fine_filters (Point A)
  let q (x : Point A) (b : B) := smooth U (fun y => p y b) x
  have charge : ∀ x, Charge (q x) := smooth_additive U fine p
    (Eventually.of_forall fun x => (hp x).1) (Eventually.of_forall fun x => (hp x).2.1)
    (fun a b d => Eventually.of_forall fun x => (hp x).2.2 _ _ d)
  have read (b) : Readable (fun x => q x b) := smooth_readable U lift _
  choose e he using fun b => (read b).positive
  let R (b : B) := (stoneTruth A).symm (e b)
  have sup (b) : ∀ᶠ x in residual (Point A), 0 < q x b ↔ x (R b) :=
    pos_stone.mp (by dsimp only [R]; rw [OrderIso.apply_symm_apply]; exact he b)
  refine ⟨R,q,⟨charge,read,sup⟩,?_,?_⟩
  · intro b c zero
    rw [← disjoint_iff,← le_compl_iff_disjoint_right]
    apply (trace_residual_le _ _).mp
    filter_upwards [sup b,fix _ (trace_open c).measurableSet] with x hx ex
    intro hc
    rw [map_compl']
    have off : q x b = 0 := by
      apply tendsto_nhds_unique (smooth_tendsto U (fun y => p y b) x)
      apply tendsto_const_nhds.congr'
      filter_upwards [ex.mpr hc] with y hy
      exact (zero y hy).symm
    exact fun h => (hx.mpr h).ne' off
  intro b c r pos lb
  apply (trace_residual_le _ _).mp
  filter_upwards [sup b,fix _ (trace_open c).measurableSet] with x hx ex
  intro hc
  apply hx.mp
  apply pos.trans_le
  apply ge_of_tendsto (smooth_tendsto U (fun y => p y b) x)
  filter_upwards [ex.mpr hc] with y hy
  exact lb y hy


variable (f : CompleteLatticeHom M A) (j : CompleteLatticeHom M B) (D : Set M)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)

include dense in
theorem regular_upper (p : Point A → B → ℝ≥0∞) (hp : ∀ x, Charge (p x))
    (pin : ∀ t ∈ D, ∀ x : Point A, x (f t) → p x (j t) = 1)
    (R : B → A) (off : ∀ b c, (∀ x : Point A, x c → p x b = 0) → c ⊓ R b = ⊥)
    (b : B) : R b ≤ f (project j b) := by
  rw [← project_le,← disjoint_compl_right_iff,disjoint_iff]
  by_contra ne
  obtain ⟨t,ht,nt,le⟩ := dense _ ne
  have dis : t ⊓ project j b = ⊥ :=
    bot_unique ((inf_le_inf (le.trans inf_le_right) le_rfl).trans (show (project j b)ᶜ ⊓ project j b = ⊥ by simp).le)
  have d := (project_inf_eq_bot j).mp dis
  have z : f t ⊓ R b = ⊥ := off b _ fun x hx => by
    rw [← (hp x).full_cut (pin t ht x hx) b,inf_comm,d,(hp x).1]
  exact nt ((inf_eq_left.mpr (le.trans inf_le_left)).symm.trans ((project_inf_eq_bot f).mpr z))

variable {I : Type*} [Countable I] [Nonempty I]

include dense in
theorem strict_possible (p : I → Point A → B → ℝ≥0∞) (hp : ∀ i x, Charge (p i x))
    (pin : ∀ i, ∀ t ∈ D, ∀ x : Point A, x (f t) → p i x (j t) = 1)
    (hit : ∀ b : B, b ≠ ⊥ → ∃ (i : I) (c : A) (r : ℝ≥0∞), c ≠ ⊥ ∧ 0 < r ∧
      ∀ x : Point A, x c → r ≤ p i x b) :
    ∃ (e : B → A), ∃ q, StrictName e q ∧ ∀ b, project f (e b) = project j b := by
  choose R q hq off lb using fun i => regular_support (p i) (hp i)
  let e (b : B) := ⨆ i, R i b
  obtain ⟨v,hv⟩ := strict_mixture R q hq e (fun _ => rfl)
  have upper (b : B) : project f (e b) ≤ project j b :=
    (project_le f).mpr (iSup_le fun i => regular_upper f j D dense (p i) (hp i) (pin i)
      (R i) (off i) b)
  have nz (b : B) (ne : b ≠ ⊥) : e b ≠ ⊥ := by
    obtain ⟨i,c,r,hc,hr,h⟩ := hit b ne
    exact fun z => hc (bot_unique (((lb i b c r hr h).trans (le_iSup (fun k => R k b) i)).trans_eq z))
  refine ⟨e,v,hv,fun b => le_antisymm (upper b) ?_⟩
  rw [← disjoint_compl_right_iff,disjoint_iff,inf_comm,project_inf_eq_bot j]
  let t := (project f (e b))ᶜ
  by_contra ne
  have lo : e (j t ⊓ b) ≤ f t := (project_le f).mp
    ((upper _).trans ((project_le j).mpr inf_le_left))
  have hi := hv.mono (inf_le_right (a := j t) (b := b))
  have bad : f t ⊓ e b = ⊥ := (project_inf_eq_bot f).mp (by simp [t])
  exact nz _ ne (bot_unique ((le_inf lo hi).trans_eq bad))


theorem StrictName.translate {e : B → A} {q : Point A → B → ℝ≥0∞}
    (h : StrictName e q) (β : A ≃o A) :
    StrictName (fun b => β (e b))
      (fun x => q (stonePull (BoundedLatticeHom.ofClass β) x)) := by
  let g : BoundedLatticeHom A A := .ofClass β
  have gc : GaloisConnection β.symm g := fun _ _ => β.symm_apply_le
  exact ⟨fun x => h.charge _,fun b => readable_pull g _ gc (h.read b),
    fun b => (residual_pull g _ gc).eventually (h.support b)⟩

theorem StrictName.orbit {e : B → A} {q : Point A → B → ℝ≥0∞}
    (h : StrictName e q) (β : I → A ≃o A)
    (sat : ∀ a, (⨆ g, β g a) = f (project f a))
    (eq : ∀ b, project f (e b) = project j b) :
    ∃ p, StrictName (Relative.foot j f) p := by
  refine strict_mixture (fun i b => β i (e b)) _ (fun i => h.translate (β i)) _ ?_
  intro b
  rw [sat,eq]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
