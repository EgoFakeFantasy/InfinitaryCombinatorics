import Formalizations.CHBracket.Coherence

/-!
# Synchronized finite fronts (Lemma 3.2)

The meet of the projections at a node has an operational meaning:
after refining one prefix, **every** child has a continuation whose
restriction is that exact prefix. The choices below the child can
themselves be finite trees of this kind.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section
universe u v

/-- Finite intersection of downward closed dense requirements below p. -/
theorem meet_finite {P : Type*} [Preorder P] {D : Type*} [Finite D]
    (R : D → P → Prop) (p : P)
    (down : ∀ d x y, y ≤ x → R d x → R d y)
    (dense : ∀ d, ∀ x ≤ p, ∃ y ≤ x, R d y) :
    ∃ q ≤ p, ∀ d, R d q := by
  have aux (s : Set D) (hs : s.Finite) : ∃ q ≤ p, ∀ d ∈ s, R d q := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨p,le_rfl,fun _ h => h.elim⟩
    | @insert d s _ _ ih =>
      obtain ⟨x,l,hx⟩ := ih
      obtain ⟨y,k,hy⟩ := dense d x l
      refine ⟨y,k.trans l,fun e h => ?_⟩
      rcases mem_insert_iff.mp h with rfl|he
      · exact hy
      exact down e _ _ k (hx _ he)
  simpa using aux univ finite_univ

variable {I : Type v} [LinearOrder I] {A B : System.{u} I} {i j : I}

/-- Replacing an initial segment leaves a valid stronger condition with
exactly the indicated restriction. -/
def System.Exact (B : System.{u} I) : Prop :=
  ∀ {i j} (l : i ≤ j) (r : B.P j) (q : B.P i), q ≤ B.cut l r →
    ∃ s ≤ r, B.cut l s = q

theorem System.continuation (B : System.{u} I) (l : i ≤ j)
    {p : B.P i} {b : B.BA j} (h : cone p ≤ project (B.incl l) b) :
    ∃ r : B.P j, B.cut l r ≤ p ∧ cone r ≤ b := by
  have ne : B.incl l (cone p) ⊓ b ≠ ⊥ := fun e =>
    cone_pos p ((inf_eq_left.mpr h).symm.trans ((project_inf_eq_bot _).mpr e))
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := cone_dense.2 _ ne
  have sub := (B.below_iff l).mp (hr.trans inf_le_left)
  obtain ⟨s,sr,sp⟩ := (cone_compat (p := B.cut l r) (q := p)).mp (by
    rw [inf_eq_left.mpr sub]
    exact cone_pos _)
  obtain ⟨t,tr,ts⟩ := (B.proj l).lift r s sr
  exact ⟨t,ts.trans sp,(cone_mono tr).trans (hr.trans inf_le_right)⟩

namespace Marks

/-- The root label is the actual first-system condition at the cut.
Each leaf carries its prescribed Boolean event, possibly the top event. -/
inductive Front (M : Marks A B) : ∀ i, A.P i → Type (max u v) where
  | leaf {i : I} (p : A.P i) (b : B.BA i) : Front M i p
  | split {i j : I} {p : A.P i} (l : i ≤ j) {n : ℕ}
      (q : Fin (n+1) → A.P j) (cut : ∀ a, A.cut l (q a) = p)
      (sub : ∀ a, Front M j (q a)) : Front M i p

namespace Front
variable {M : Marks A B} {p : A.P i}

def value : {i : I} → {p : A.P i} → M.Front i p → B.BA i
  | _, _, .leaf p b => cone (M.mark p) ⊓ b
  | _, _, .split l _ _ sub => Finset.univ.inf (fun a => project (B.incl l) (sub a).value)

def Ready (T : M.Tower) : {i : I} → {p : A.P i} → M.Front i p → Prop
  | i, _, .leaf p b => cone p ≤ T.π i b
  | _, _, .split _ _ _ sub => ∀ a, (sub a).Ready T

def Realizes : {i : I} → {p : A.P i} → M.Front i p → B.P i → Prop
  | _, _, .leaf p b, r => r ≤ M.mark p ∧ cone r ≤ b
  | _, p, .split l _ _ sub, r => r ≤ M.mark p ∧
      ∀ a, ∃ s, B.cut l s = r ∧ (sub a).Realizes s

theorem value_le (F : M.Front i p) : F.value ≤ cone (M.mark p) := by
  induction F with
  | leaf => exact inf_le_left
  | split l q cut sub ih =>
    rw [value]
    refine (Finset.inf_le (Finset.mem_univ 0)).trans ?_
    have h := (project_le (B.incl l)).mpr ((ih 0).trans (le_map_project _ _))
    rwa [B.pr_cone,M.commute,cut] at h

theorem mapped (F : M.Front i p) (T : M.Tower) (h : F.Ready T) :
    cone p ≤ T.π i F.value := by
  induction F with
  | leaf p b =>
    rw [value,map_inf]
    exact le_inf (T.tag p) h
  | split l q cut sub ih =>
    rw [value,map_finset_inf]
    apply Finset.le_inf
    intro a _
    have ht := T.project_tag l (ih a (h a))
    rw [cut] at ht
    exact ht

theorem weaken (exactCut : B.Exact) (F : M.Front i p) {r s}
    (le : s ≤ r) (h : F.Realizes r) : F.Realizes s := by
  induction F with
  | leaf p b => exact ⟨le.trans h.1,(cone_mono le).trans h.2⟩
  | split l q cut sub ih =>
    refine ⟨le.trans h.1,fun a => ?_⟩
    obtain ⟨u,hu,e⟩ := h.2 a
    obtain ⟨v,vu,hv⟩ := exactCut l u s (le.trans_eq hu.symm)
    exact ⟨v,hv,ih a vu e⟩

theorem realize (exactCut : B.Exact) (F : M.Front i p) {r}
    (h : cone r ≤ F.value) : ∃ s ≤ r, F.Realizes s := by
  induction F with
  | leaf p b =>
    have t : cone r ≤ cone (M.mark p) := h.trans inf_le_left
    obtain ⟨s,sr,sp⟩ := (cone_compat (p := r) (q := M.mark p)).mp
      (by rw [inf_eq_left.mpr t]; exact cone_pos _)
    exact ⟨s,sr,sp,(cone_mono sr).trans (h.trans inf_le_right)⟩
  | @split i j p l n q cut sub ih =>
    let F' := Front.split l q cut sub
    have h' : cone r ≤ cone (M.mark p) := h.trans F'.value_le
    obtain ⟨r₀,rr,rp⟩ := (cone_compat (p := r) (q := M.mark p)).mp
      (by rw [inf_eq_left.mpr h']; exact cone_pos _)
    let R (a : Fin (n+1)) (x : B.P i) :=
      ∃ s, B.cut l s = x ∧ (sub a).Realizes s
    have down (a) (x y : B.P i) (le : y ≤ x) (hx : R a x) : R a y := by
      obtain ⟨s,e,hs⟩ := hx
      obtain ⟨t,ts,et⟩ := exactCut l s y (le.trans_eq e.symm)
      exact ⟨t,et,(sub a).weaken exactCut ts hs⟩
    have dense (a) (x : B.P i) (lx : x ≤ r₀) : ∃ y ≤ x, R a y := by
      have test : cone x ≤ project (B.incl l) (sub a).value :=
        (cone_mono (lx.trans rr)).trans
          (h.trans (Finset.inf_le (Finset.mem_univ a)))
      obtain ⟨w,lw,hw⟩ := B.continuation l test
      obtain ⟨z,zw,hz⟩ := ih a hw
      exact ⟨B.cut l z,((B.proj l).mono zw).trans lw,z,rfl,hz⟩
    obtain ⟨s,ls,hs⟩ := meet_finite R r₀ down dense
    exact ⟨s,ls.trans rr,ls.trans rp,hs⟩

/-- All prescribed leaves can be realized together, densely under the
given base restriction. This includes a front with no protected coordinate. -/
theorem simultaneous (T : M.Tower) (base : IsProjection (M.mark (i := i)))
    (exactCut : B.Exact) {q : A.P j} (F : M.Front j q)
    (l : i ≤ j) (h : F.Ready T) :
    ∀ r ≤ M.mark (A.cut l q), ∃ s, B.cut l s ≤ r ∧ F.Realizes s := by
  intro r lr
  have test := (T.base_test base).mp (T.project_tag l (F.mapped T h))
  obtain ⟨v,le,hv⟩ := B.continuation l ((cone_mono lr).trans test)
  obtain ⟨s,sv,hs⟩ := F.realize exactCut hv
  exact ⟨s,((B.proj l).mono sv).trans le,hs⟩

end Front
end Marks
end
end InfinitaryCombinatorics.Formalizations.CHBracket
