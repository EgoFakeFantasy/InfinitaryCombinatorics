import Formalizations.UniversalNull.PreparationMeet
import Formalizations.UniversalNull.PreparationStable

/-! # Play the preparation strategy with a closed auxiliary order -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! A side order can follow the preparation through the continuous
limits used in the strategy. Only chains of the indicated size have to
have lower bounds. -/
section
variable {I S : Type} [Preorder S] {s : CutLaw} {Ω : Type} [LinearOrder Ω]

def ChainBounds (S : Type) [Preorder S] (k : Cardinal.{0}) :=
  ∀ {A : Type} [LinearOrder A], #A ≤ k → ∀ w : A → S,
    Antitone w → ∃ t, ∀ j, t ≤ w j

variable [LinearOrder I] [WellFoundedLT I]

theorem History.side_step (n : #I ≤ 𝔠) (room : Room Ω)
    (closed : ChainBounds S 𝔠)
    {W : I → Prep s Ω → S → Prep s Ω → S → Prop}
    (dense : ∀ j p t, ∃ q ≤ p, ∃ u ≤ t, W j p t q u)
    {i : I} (before : ∃ j, j < i)
    {Y : ∀ j : Iio i, HistoryStage s Ω j.val} (b : History Y)
    (w : Iio i → S) (d : Antitone w) :
    ∃ z : HistoryStage s Ω i, ∃ u, z.Smooth ∧ ∀ j : Iio i,
      (Y j).Link z j.property ∧ u ≤ w j ∧
      ((∀ k, k < i → k ≤ j.val) → W j.val (Y j).now (w j) z.now u) := by
  obtain ⟨t,h⟩ := closed ((mk_subtype_le _).trans n) w d
  by_cases l : Middle i
  · obtain ⟨z,m,k⟩ := b.extend_limit n room l
    refine ⟨z,t,m,fun j => ⟨k j,h j,fun last => ?_⟩⟩
    obtain ⟨v,x,y⟩ := l.2 j.val j.property
    exact (x.not_ge (last v y)).elim
  have m : ¬ ∀ j, j < i → ∃ k, j < k ∧ k < i := fun a => l ⟨before,a⟩
  push Not at m
  obtain ⟨j,a,c⟩ := m
  have last (k) (e : k < i) : k ≤ j := le_of_not_gt fun v => (c k v).not_gt e
  let r : Iio i := ⟨j,a⟩
  obtain ⟨q,hq,u,hu,k⟩ := dense j (Y r).now (w r)
  let e := Prep.arrow hq
  refine ⟨(Y r).next a e,u,fun v => (l v).elim,fun v =>
    ⟨?_,hu.trans (d (show v ≤ r from last _ v.property)),?_⟩⟩
  · rcases (show v ≤ r from last _ v.property).eq_or_lt with z|z
    · subst v; exact (Y r).next_link a e
    exact HistoryStage.push_next (b.link z) a e
  intro eq
  have vr : v = r := Subtype.ext (le_antisymm (last _ v.property) (eq j a))
  subst v
  exact k

end

/-! Follow the full history of arrows, keeping the extra coordinate
antitone. The selected dense requirements may depend on both current
conditions. -/
section
variable {I S : Type} [Preorder S] {s : CutLaw} {Ω : Type} [LinearOrder Ω]

theorem Prep.side_thread [LinearOrder I] [WellFoundedLT I] (n : #I ≤ 𝔠) (room : Room Ω)
    (closed : ChainBounds S 𝔠)
    {W : I → Prep s Ω → S → Prep s Ω → S → Prop}
    (dense : ∀ j p t, ∃ q ≤ p, ∃ u ≤ t, W j p t q u)
    (o : I) (m : ∀ j, o ≤ j) (p : Prep s Ω) (t : S) :
    ∃ X : I → Prep s Ω, ∃ w : I → S, X o = p ∧ w o = t ∧ Antitone X ∧ Antitone w ∧
      ∀ j i, j < i → (∀ k, k < i → k ≤ j) → W j (X j) (w j) (X i) (w i) := by
  let A (i : I) := HistoryStage s Ω i × S
  let L {i j : I} (h : i < j) (x : A i) (y : A j) :=
    x.1.Link y.1 h ∧ y.2 ≤ x.2 ∧ y.1.Smooth ∧
    ((∀ k, k < j → k ≤ i) → W i x.1.now x.2 y.1.now y.2)
  have advance (i) (oi : o < i) (x : ∀ j, j < i → o ≤ j → A j)
      (old : ∀ j (hj : j < i) (sj : o ≤ j) k (jk : j < k) (hk : k < i),
        L jk (x j hj sj) (x k hk (sj.trans jk.le))) :
      ∃ y : A i, ∀ j (hj : j < i) (sj : o ≤ j), L hj (x j hj sj) y := by
    let Y (j : Iio i) := (x j.val j.property (m _)).1
    let w (j : Iio i) := (x j.val j.property (m _)).2
    have b : History Y := by
      refine ⟨fun l k => lt_trans l k,fun {j k} h =>
        (old j.val j.property (m _) k.val h k.property).1,?_⟩
      intro j
      rcases (m j.val).eq_or_lt with e|e
      · intro u
        obtain ⟨k,l⟩ := u.1
        exact (l.not_ge (e.ge.trans (m k))).elim
      exact (old o oi le_rfl j.val e j.property).2.2.1
    have d : Antitone w := by
      intro j k h
      rcases h.eq_or_lt with e|e
      · subst j; exact le_rfl
      exact (old j.val j.property (m _) k.val e k.property).2.1
    obtain ⟨z,u,h,v⟩ := History.side_step n room closed dense ⟨o,oi⟩ b w d
    exact ⟨(z,u),fun j e _ => ⟨(v ⟨j,e⟩).1,(v ⟨j,e⟩).2.1,h,(v ⟨j,e⟩).2.2⟩⟩
  obtain ⟨x,e,r⟩ := choose_thread (W := A) L o (HistoryStage.repeatAt p o,t)
    (fun j _ => ⟨(HistoryStage.repeatAt p j,t)⟩) advance
  refine ⟨fun j => (x j (m _)).1.now,fun j => (x j (m _)).2,
    congrArg (fun y : A o => y.1.now) e,congrArg Prod.snd e,?_,?_,
    fun j i h => (r j (m _) i h).2.2.2⟩
  · intro i j h
    rcases h.eq_or_lt with a|a
    · subst j; exact le_rfl
    exact (r i (m _) j a).1.le
  intro i j h
  rcases h.eq_or_lt with a|a
  · subst j; exact le_rfl
  exact (r i (m _) j a).2.1

end

/-! Distributivity of the preparation with the larger of the two
collapses. The smaller collapse will be handled by a countable argument. -/
section
variable {I S : Type} [Preorder S] {s : CutLaw} {Ω : Type} [LinearOrder Ω]

theorem Prep.side_play [LinearOrder I] [WellFoundedLT I] (n : #I ≤ 𝔠) (room : Room Ω)
    (closed : ChainBounds S 𝔠)
    {W : I → Prep s Ω → S → Prep s Ω → S → Prop}
    (dense : ∀ j p t, ∃ q ≤ p, ∃ u ≤ t, W j p t q u) (p : Prep s Ω) (t : S) :
    ∃ X : WithTop I → Prep s Ω, ∃ w : WithTop I → S,
      Antitone X ∧ Antitone w ∧ (∀ i, X i ≤ p) ∧ (∀ i, w i ≤ t) ∧
      ∀ j : I, ∃ v, (j : WithTop I) < v ∧ (∀ k, (j : WithTop I) < k → v ≤ k) ∧
        W j (X j) (w j) (X v) (w v) := by
  let U : WithTop I → Prep s Ω → S → Prep s Ω → S → Prop :=
    WithTop.recTopCoe (fun _ _ _ _ => True) W
  have d : ∀ j p t, ∃ q ≤ p, ∃ u ≤ t, U j p t q u := by
    intro j a b
    induction j using WithTop.recTopCoe with
    | top => exact ⟨a,le_rfl,b,le_rfl,trivial⟩
    | coe i => exact dense i a b
  obtain ⟨o,_,om⟩ := wellFounded_lt.has_min (Set.univ : Set (WithTop I)) ⟨⊤,trivial⟩
  have m (j : WithTop I) : o ≤ j := le_of_not_gt (om j trivial)
  obtain ⟨X,w,l,a,e,h,k⟩ := Prep.side_thread (show #(WithTop I) ≤ 𝔠 from small_option n)
    room closed d o m p t
  refine ⟨X,w,e,h,fun i => (e (m i)).trans_eq l,fun i => (h (m i)).trans_eq a,fun j => ?_⟩
  obtain ⟨v,b,c⟩ := wellFounded_lt.has_min (Set.Ioi (j : WithTop I))
    ⟨⊤,WithTop.coe_lt_top _⟩
  exact ⟨v,b,fun k z => le_of_not_gt (c k z),
    k j v b fun i u => le_of_not_gt fun z => c i z u⟩

theorem Prep.side_meet (n : #I ≤ 𝔠) (room : Room Ω) (closed : ChainBounds S 𝔠)
    {U : I → Prep s Ω → S → Prop} (dense : ∀ i p t, ∃ q ≤ p, ∃ u ≤ t, U i q u)
    (p : Prep s Ω) (t : S) : ∃ q ≤ p, ∃ u ≤ t, ∀ i, ∃ r, q ≤ r ∧ ∃ v, u ≤ v ∧ U i r v := by
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT I
  obtain ⟨X,w,d,e,h,k,a⟩ := Prep.side_play n room closed (W := fun j _ _ => U j) dense p t
  refine ⟨X ⊤,h _,w ⊤,k _,fun j => ?_⟩
  obtain ⟨v,_,_,b⟩ := a j
  exact ⟨X v,d le_top,w v,e le_top,b⟩

end

/-! Stabilization under simultaneous refinement of the preparation
and a closed side order. Strict growth of the local values would give
uncountably many disjoint positive elements on a single top. -/
section
variable {I S : Type} [Preorder S] {s : CutLaw} {Ω : Type} [LinearOrder Ω]

theorem Prep.side_stable (size : #I = 𝔠) (room : Room Ω) (closed : ChainBounds S 𝔠)
    (f : ∀ p : Prep s Ω, S → p.Q)
    (mono : ∀ {p q} (h : q ≤ p) {t u} (_ : u ≤ t), (Prep.up h).map (f p t) ≤ f q u)
    (p : Prep s Ω) (t : S) :
    ∃ q ≤ p, ∃ u ≤ t, ∀ r (h : r ≤ q) v, v ≤ u → (Prep.up h).map (f q u) = f r v := by
  by_contra fail
  let U (_ : I) (a : Prep s Ω) (x : S) (b : Prep s Ω) (y : S) :=
    a ≤ p → x ≤ t → ∀ h : b ≤ a, (Prep.up h).map (f a x) < f b y
  have enough (j) (a : Prep s Ω) (x : S) : ∃ b ≤ a, ∃ y ≤ x, U j a x b y := by
    by_cases e : a ≤ p ∧ x ≤ t
    · have no : ¬ ∀ b (h : b ≤ a) y, y ≤ x → (Prep.up h).map (f a x) = f b y :=
        fun z => fail ⟨a,e.1,x,e.2,z⟩
      push Not at no
      obtain ⟨b,h,y,l,n⟩ := no
      exact ⟨b,h,y,l,fun _ _ _ => lt_of_le_of_ne (mono h l) n⟩
    exact ⟨a,le_rfl,x,le_rfl,fun l k => (e ⟨l,k⟩).elim⟩
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT I
  obtain ⟨X,w,d,g,h,l,k⟩ := Prep.side_play size.le room closed enough p t
  choose v a b z using k
  let y (i : WithTop I) := (Prep.up (d (le_top : i ≤ ⊤))).map (f (X i) (w i))
  apply (X ⊤).good.charged.no_intervals size (fun i => y i) (fun i => y (v i))
  · intro i
    have o := (Prep.up (d (le_top : v i ≤ ⊤))).strict_map (z i (h _) (l _) (d (a i).le))
    rw [Prep.up_apply] at o
    exact o
  intro i j ij
  have step := b i j (WithTop.coe_lt_coe.mpr ij)
  have o := OrderHomClass.mono (Prep.up (d (le_top : (j : WithTop I) ≤ ⊤))).map
    (mono (d step) (g step))
  rw [Prep.up_apply] at o
  exact o

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
