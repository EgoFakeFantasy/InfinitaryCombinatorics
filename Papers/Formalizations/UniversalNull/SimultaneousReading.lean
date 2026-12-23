import Formalizations.UniversalNull.ProductSections
import Formalizations.UniversalNull.SideStabilization
import Formalizations.UniversalNull.JointReading
import Formalizations.UniversalNull.ChargeThresholds
import Formalizations.UniversalNull.CaptureCriterion

/-! # Read many countable rows below one common condition -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! The lower sections of a product event are monotone in the
closed side coordinate. They can be made constant on a whole zone,
including after every further refinement of that coordinate. -/
section
variable {D : Type} [CompleteBooleanAlgebra D] {S R : Type} [Preorder S] [Preorder R]
    (f : Boxes SetAlgebra D S R)
    {p q : Prep fairLaw SetOrder} {t u : S} {r l : R} {x : D}

abbrev oldCompletion := codedCompletion fairLaw SetOrder

def Boxes.sectionAt (t : S) (r : R) (x : D) := oldCompletion.symm (f.below t r x)

def Boxes.Steady (p : Prep fairLaw SetOrder) (t : S) (r : R) (x : D) :=
  ∃ a : p.Q, ∀ u ≤ t, p.Read (f.sectionAt u r x) a

theorem Boxes.steady_dense (closed : ChainBounds S 𝔠) (r : R) (x : D)
    (p : Prep fairLaw SetOrder) (t : S) :
    ∃ q ≤ p, ∃ u ≤ t, f.Steady q u r x := by
  let g (p : Prep fairLaw SetOrder) (t : S) := p.inside (f.sectionAt t r x)
  have mono {a b : Prep fairLaw SetOrder} (h : b ≤ a) {t u : S} (k : u ≤ t) :
      (Prep.up h).map (g a t) ≤ g b u := by
    apply Prep.le_inside
    rw [← Prep.cell_step h]
    exact inf_le_right.trans ((a.inside_le _).trans
      (oldCompletion.symm.monotone (f.below_mono k le_rfl le_rfl)))
  obtain ⟨q,h,u,k,b⟩ := Prep.side_stable label_size (room_of_cof (small_wide fairLaw).large)
    closed g mono p t
  exact ⟨q,h,u,k,g q u,fun v l => Prep.read_of_stable fun z e => b z e v l⟩

theorem Boxes.steady_many (closed : ChainBounds S 𝔠)
    (small : #R ≤ 𝔠) {I : Type} (size : #I ≤ 𝔠) (X : I → D)
    (p : Prep fairLaw SetOrder) (t : S) :
    ∃ q ≤ p, ∃ u ≤ t, ∀ i r, f.Steady q u r (X i) := by
  have a := bounded_prod (le_refl (𝔠 : Cardinal.{0})) size small
  obtain ⟨q,h,u,k,g⟩ := Prep.side_meet a (room_of_cof (small_wide fairLaw).large)
    closed (fun j : I × R => f.steady_dense closed j.2 (X j.1)) p t
  refine ⟨q,h,u,k,fun i r => ?_⟩
  obtain ⟨b,l,v,m,z,w⟩ := g (i,r)
  exact ⟨(Prep.up l).map z,fun a y => (w a (y.trans m)).up l⟩

end

/-! A monotone map from a countably closed order to a charged
algebra is constant on some cone below any given condition. Decide
countably many rational tests of one strictly positive charge. -/
section
variable {I S : Type} [Preorder S] {s : CutLaw} {Ω : Type} [LinearOrder Ω]

theorem ChainBounds.meet_countable (h : ChainBounds S ℵ₀) [Countable I]
    {U : I → S → Prop} (dense : ∀ i t, ∃ u ≤ t, U i u)
    (t : S) : ∃ v ≤ t, ∀ i, ∃ u, v ≤ u ∧ U i u := by
  classical
  rcases isEmpty_or_nonempty I with z|z
  · exact ⟨t,le_rfl,fun i => isEmptyElim i⟩
  obtain ⟨e,b⟩ := exists_surjective_nat I
  choose g a m using dense
  let w (n : ℕ) : S := Nat.rec (motive := fun _ => S) t (fun k x => g (e k) x) n
  have down : Antitone w := antitone_nat_of_succ_le (fun i => a _ _)
  obtain ⟨v,l⟩ := h mk_nat.le w down
  refine ⟨v,l 0,fun i => ?_⟩
  obtain ⟨k,rfl⟩ := b i
  exact ⟨w (k+1),l (k+1),m (e k) (w k)⟩

variable {Q : Type} [CompleteBooleanAlgebra Q]

theorem Charged.strict_real (h : Charged Q) : ∃ g : Q → ℝ, StrictMono g := by
  obtain ⟨p,m,n⟩ := h
  refine ⟨fun a => (p a).toReal,fun a b l => ?_⟩
  have k : b ⊓ aᶜ ≠ ⊥ := fun e => l.not_ge (disjoint_compl_right_iff.mp (disjoint_iff.mpr e))
  have u := (ENNReal.add_lt_add_iff_left (charge_finite m a)).mpr (n _ k)
  rw [add_zero,← m.2.2 _ _ (disjoint_iff.mp (disjoint_compl_right.mono le_rfl inf_le_right))] at u
  exact (ENNReal.toReal_lt_toReal (charge_finite m a) (charge_finite m b)).mpr
    (u.trans_le (m.mono (sup_le l.le inf_le_left)))

theorem Charged.on_cone (h : Charged Q) (c : ChainBounds S ℵ₀) (t : S)
    {w : S → Q} (d : Antitone w) :
    ∃ u ≤ t, ∀ v ≤ u, w u = w v := by
  obtain ⟨g,m⟩ := h.strict_real
  let U (q : ℚ) (r : S) := (q : ℝ) < g (w r) ∨ ∀ l ≤ r, g (w l) ≤ (q : ℝ)
  have enough (q : ℚ) (r : S) : ∃ u ≤ r, U q u := by
    by_cases k : ∀ l ≤ r, g (w l) ≤ (q : ℝ)
    · exact ⟨r,le_rfl,.inr k⟩
    push Not at k
    obtain ⟨l,e,z⟩ := k
    exact ⟨l,e,.inl z⟩
  obtain ⟨u,l,b⟩ := c.meet_countable enough t
  refine ⟨u,l,fun v e => ?_⟩
  by_contra k
  obtain ⟨q,j,z⟩ := exists_rat_btwn (m (lt_of_le_of_ne (d e) k))
  obtain ⟨r,i,a|a⟩ := b q
  · exact j.not_ge (a.le.trans (m.monotone (d i)))
  exact z.not_ge (a _ (e.trans i))

end

/-! Once both sections stabilize the old value is an exact reading.
The small side condition needed for one event depends on that event. -/
section
variable {D : Type} [CompleteBooleanAlgebra D] {S R : Type} [Preorder S] [Preorder R]
    (f : Boxes SetAlgebra D S R)
    {p q : Prep fairLaw SetOrder} {t u : S} {r l : R} {x : D}

theorem Boxes.of_constant {c : SetAlgebra}
    (h : ∀ u ≤ t, ∀ l ≤ r, c ⊓ f.below u l x ≤ f.below t r x) :
    f.Local c t r x (f.below t r x) := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra bad
    obtain ⟨b,k,n,u,w,l,d,z⟩ := f.refine bad (inf_le_left.trans inf_le_left)
    have e := (le_inf k (f.le_below.mpr (z.trans (inf_le_left.trans inf_le_right)))).trans
      (h u w l d)
    exact f.pos n u l (bot_unique ((le_inf ((f.reflect _ _).mpr e)
      (z.trans inf_le_right)).trans inf_compl_eq_bot.le))
  rw [← f.add_base]
  exact (f.step inf_le_right le_rfl le_rfl).trans (f.below_spec t r x)

theorem Boxes.decide_one (closed : ChainBounds R ℵ₀) (h : ∀ l, f.Steady p t l x)
    (r : R) : ∃ l ≤ r, f.Local (oldCompletion p.zone) t l x (f.below t l x) := by
  choose w m using h
  have down : Antitone w := by
    intro i j d
    apply (Prep.cell_le_iff _ _).mp
    rw [← show p.zone ⊓ _ = _ from m j t le_rfl,← show p.zone ⊓ _ = _ from m i t le_rfl]
    exact inf_le_inf_left _ (oldCompletion.symm.monotone (f.below_mono le_rfl d le_rfl))
  obtain ⟨k,d,a⟩ := p.good.charged.on_cone closed r down
  refine ⟨k,d,f.of_constant fun u i l j => ?_⟩
  apply oldCompletion.symm.le_iff_le.mp
  rw [InfHomClass.map_inf,oldCompletion.symm_apply_apply]
  change p.zone ⊓ f.sectionAt u l x ≤ f.sectionAt t k x
  exact (m l u i).le.trans ((congrArg p.cell (a _ j).symm).le.trans
    ((m k t le_rfl).ge.trans inf_le_right))

theorem Boxes.decide_row {J : Type} [Countable J] (closed : ChainBounds R ℵ₀)
    (X : J → D) (h : ∀ i l, f.Steady p t l (X i)) (r : R) :
    ∃ l ≤ r, ∃ a : J → SetAlgebra, ∀ i, f.Local (oldCompletion p.zone) t l (X i) (a i) := by
  obtain ⟨l,d,a⟩ := closed.meet_countable (fun i => f.decide_one closed (h i)) r
  choose v k b using a
  exact ⟨l,d,fun i => f.below t (v i) (X i),fun i =>
    (b i).narrow (f.step le_rfl le_rfl (k i))⟩

end

/-! Read at most continuum many countable rows on one refined
old condition and one large side condition. The small side extension
can be chosen afresh for each row and each starting point. -/
section
variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {S R : Type} [Preorder S] [Preorder R]
variable (f : Boxes C D S R) {a b : C} {t u : S} {r l : R} {x y : D}

def Boxes.Uniform : Prop :=
  ∀ {I J : Type} [Countable J], #I ≤ 𝔠 → ∀ (X : I → J → D) (a : C), a ≠ ⊥ →
    ∀ t : S, ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∀ i r, ∃ l ≤ r, ∃ w : J → C,
      ∀ j, f.Local b u l (X i j) (w j)

theorem Boxes.uniform_old (g : Boxes SetAlgebra D S R)
    (closed : ChainBounds S 𝔠) (count : ChainBounds R ℵ₀) (small : #R ≤ 𝔠) :
    g.Uniform := by
  intro I J _ size X a m t
  have pos : oldCompletion.symm a ≠ ⊥ := by
    rwa [← oldCompletion.symm.map_bot,ne_eq,oldCompletion.symm.injective.eq_iff]
  obtain ⟨p,v,k,d⟩ := Prep.read_positive (room_of_cof (small_wide fairLaw).large) pos
  have w := bounded_prod (le_refl (𝔠 : Cardinal.{0})) size
    ((mk_le_aleph0_iff.mpr (inferInstance : Countable J)).trans aleph0_le_continuum)
  obtain ⟨q,h,u,l,z⟩ := g.steady_many closed small w (fun i : I × J => X i.1 i.2) p t
  let b := q.cell ((Prep.up h).map v)
  have ne : b ≠ ⊥ := fun e => (Prep.up h).pos_map k (Prep.cell_zero.mp e)
  refine ⟨oldCompletion b,oldCompletion.le_symm_apply.mp (d.up h).recover,
    ?_,u,l,fun i r => ?_⟩
  · rw [← oldCompletion.map_bot,ne_eq,oldCompletion.injective.eq_iff]
    exact ne
  obtain ⟨r',y,F,e⟩ := g.decide_row count (X i) (fun j => z (i,j)) r
  exact ⟨r',y,F,fun j =>
    (e j).narrow (g.step (oldCompletion.monotone (q.cell_zone _)) le_rfl le_rfl)⟩

theorem Boxes.Uniform.read {f : Boxes C D S R} (h : f.Uniform) {J : Type} [Countable J]
    (X : J → D) (m : a ≠ ⊥) (t : S) (r : R) :
    ∃ b ≤ a, b ≠ ⊥ ∧ ∃ u ≤ t, ∃ l ≤ r, ∃ w : J → C, ∀ j, f.Local b u l (X j) (w j) := by
  obtain ⟨b,k,n,u,d,z⟩ := h (mk_le_aleph0_iff.mpr (inferInstance : Countable Unit)
    |>.trans aleph0_le_continuum) (fun _ => X) a m t
  exact ⟨b,k,n,u,d,z () r⟩

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
