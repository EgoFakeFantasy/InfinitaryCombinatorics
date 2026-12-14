import InfinitaryCombinatorics.MAD.OrbitWord

/-!
# Cancellations and almost disjoint partial orbits

An invariant sufficient for Guzmán's nice-pair construction, with strictly
reduced words. Distinct *defined* paths cannot identify seed points.
No assumption that partial images are infinite is made.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Cardinal

noncomputable section

def Free (S : Set Shift) : Prop :=
  ∀ ⦃w : Word⦄, Over S w → Red w → ∀ ⦃p : Point⦄, Path w p p → w = []

def Seed (A : Set (Set ℕ)) (p : Point) : Prop := ∃ a ∈ A, On p a

def Separated (S : Set Shift) (A : Set (Set ℕ)) : Prop :=
  ∀ ⦃w : Word⦄, Over S w → Red w → ∀ ⦃p q : Point⦄,
    Seed A p → Seed A q → Path w p q → w = []

structure Good (S : Set Shift) (A : Set (Set ℕ)) : Prop where
  ad : ADFamily A
  free : Free S
  sep : Separated S A

/-- Only infinite images under reduced words, including the empty word. -/
def family (S : Set Shift) (A : Set (Set ℕ)) : Set (Set ℕ) :=
  {b | b.Infinite ∧ ∃ a ∈ A, ∃ w, Over S w ∧ Red w ∧ orbit w a = b}

variable {S T : Set Shift} {A B : Set (Set ℕ)} {u v w : Word}
  {l : Letter} {a b s : Set ℕ} {p q r : Point}

theorem Good.initial (ha : ADFamily A) : Good ∅ A := by
  have h : ∀ ⦃w : Word⦄, Over ∅ w → w = [] := by
    rintro (_|⟨_,_⟩) hw
    · rfl
    · exact False.elim ((over_cons.mp hw).1)
  exact ⟨ha,fun _ hw _ _ _ => h hw,fun _ hw _ _ _ _ _ _ => h hw⟩

theorem subset_family (S : Set Shift) (ha : ADFamily A) : A ⊆ family S A :=
  fun a h => ⟨ha.1 a h,a,h,[],over_nil,red_nil,rfl⟩

theorem family_mono (h : S ⊆ T) (k : A ⊆ B) : family S A ⊆ family T B := by
  rintro _ ⟨hi,a,ha,w,hw,hr,rfl⟩
  exact ⟨hi,a,k ha,w,hw.mono h,hr,rfl⟩

/-- Two paths with common endpoint either coincide or give a
nonempty reduced path between their starting points. -/
theorem cancel_or_path (hu : Over S u) (hru : Red u) (hv : Over S v) (hrv : Red v)
    (h : Path u p r) (k : Path v q r) :
    (u = v ∧ p = q) ∨ ∃ w, Over S w ∧ Red w ∧ w ≠ [] ∧ Path w p q := by
  induction u generalizing v r with
  | nil =>
    change p = r at h
    subst r
    rcases v with _|⟨l,v⟩
    · exact Or.inl ⟨rfl,Eq.symm k⟩
    · exact Or.inr ⟨_,hv.rev,hrv.rev,by simp,k.rev⟩
  | cons l u ih =>
    rcases v with _|⟨m,v⟩
    · change q = r at k
      subst r
      exact Or.inr ⟨_,hu,hru,by simp,h⟩
    by_cases hl : m = l
    · subst m
      obtain ⟨r',hr',he⟩ := h
      obtain ⟨t,ht,hf⟩ := k
      have e := he.cancel hf
      subst t
      rcases ih (over_cons.mp hu).2 hru.tail (over_cons.mp hv).2 hrv.tail hr' ht with
        ⟨rfl,rfl⟩ | h'
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr h'
    exact Or.inr ⟨_,over_append.mpr ⟨hv.rev,hu⟩,hrv.join hru hl,
      by simp,path_append.mpr ⟨r,h,k.rev⟩⟩

theorem Free.paths (hs : Free S) (hu : Over S u) (hru : Red u) (hv : Over S v)
    (hrv : Red v) (h : Path u p q) (k : Path v p q) : u = v := by
  rcases cancel_or_path hu hru hv hrv h k with ⟨e,_⟩ | ⟨_,hw,hr,hn,hp⟩
  · exact e
  · exact (hn (hs hw hr hp)).elim

/-- Exact finite agreement for partial functions, measured on their
common domain. This does not require a reduced word to have infinite domain. -/
theorem free_iff : Free S ↔
    ∀ u v, Over S u → Red u → Over S v → Red v → u ≠ v →
      {i | ∃ j, Walk u i j ∧ Walk v i j}.Finite := by
  constructor
  · intro h u v hu hru hv hrv hn
    rw [← not_infinite,agreement_iff]
    rintro ⟨_,_,h₁,h₂⟩
    exact hn (h.paths hu hru hv hrv h₁ h₂)
  · intro h w hw hr p hp
    by_contra hn
    exact ((agreement_iff (u := w) (v := [])).mpr ⟨p,p,hp,rfl⟩)
      (h w [] hw hr over_nil red_nil hn)

theorem Good.unique (hg : Good S A)
    (ha : a ∈ A) (hb : b ∈ A) (hu : Over S u) (hru : Red u)
    (hv : Over S v) (hrv : Red v) (h : On r (orbit u a)) (k : On r (orbit v b)) :
    u = v ∧ a = b := by
  obtain ⟨p,hp,he⟩ := on_orbit.mp h
  obtain ⟨q,hq,hf⟩ := on_orbit.mp k
  rcases cancel_or_path hu hru hv hrv he hf with ⟨e,rfl⟩ | ⟨_,hw,hr,hn,hpq⟩
  · exact ⟨e,Classical.byContradiction fun hne => finite_inter.mp (hg.ad.2 a ha b hb hne) p hp hq⟩
  · exact (hn (hg.sep hw hr ⟨a,ha,hp⟩ ⟨b,hb,hq⟩ hpq)).elim

theorem Good.family_ad (hg : Good S A) : ADFamily (family S A) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro _ ⟨_,a,ha,u,hu,hru,rfl⟩ _ ⟨_,b,hb,v,hv,hrv,rfl⟩ hne
  apply finite_inter.mpr
  intro r h k
  obtain ⟨rfl,rfl⟩ := hg.unique ha hb hu hru hv hrv h k
  exact hne rfl

private theorem encode {w : Word} (h : Over S w) :
    ∃ v : List (S × Bool), v.map (fun x => (x.1.val,x.2)) = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons l w ih =>
    obtain ⟨v,hv⟩ := ih (over_cons.mp h).2
    refine ⟨(⟨l.1,(over_cons.mp h).1⟩,l.2) :: v,?_⟩
    rw [List.map_cons,hv]

theorem family_card {κ : Cardinal} (hk : ℵ₀ ≤ κ) (hs : #S ≤ κ) (ha : #A ≤ κ) :
    #(family S A) ≤ κ := by
  let f : List (S × Bool) × A → Set ℕ :=
    fun x => orbit (x.1.map (fun l => (l.1.val,l.2))) x.2.val
  have h : family S A ⊆ range f := by
    rintro _ ⟨_,a,ha',w,hw,_,rfl⟩
    obtain ⟨v,rfl⟩ := encode hw
    exact ⟨(v,⟨a,ha'⟩),rfl⟩
  refine (mk_le_mk_of_subset h).trans (mk_range_le.trans ?_)
  simp only [mk_prod, lift_id]
  apply mul_le_of_le hk _ ha
  refine (mk_list_le_max _).trans (max_le hk ?_)
  simp only [mk_prod,lift_id,mk_bool]
  exact mul_le_of_le hk hs ((by simp :
    (2 : Cardinal) ≤ ℵ₀).trans hk)

theorem step_cancel (l : Letter) (s : Set ℕ) : step (bar l) (step l s) ⊆ s := by
  rcases l with ⟨f,_|_⟩
  · exact image_preimage_subset f s
  · exact (preimage_image_eq s f.injective).subset

/-- A cancelled pair with the inverse on the right can shrink a set;
only containment, not equality, is needed here. -/
theorem step_family (hl : l.1 ∈ S) (hb : b ∈ family S A) :
    (step l b).Finite ∨ ∃ a ∈ family S A, step l b ⊆ a := by
  rcases hb with ⟨_,a,ha,w,hw,hr,rfl⟩
  by_cases h : (step l (orbit w a)).Finite
  · exact Or.inl h
  right
  by_cases h' : Red (l :: w)
  · exact ⟨_,⟨h,a,ha,_,over_cons.mpr ⟨hl,hw⟩,h',rfl⟩,Subset.rfl⟩
  rcases w with _|⟨k,w⟩
  · exact (h' red_singleton).elim
  have e : l = bar k := Classical.byContradiction fun hn =>
    h' (List.isChain_cons_cons.mpr ⟨hn,hr⟩)
  subst l
  have hsub := step_cancel k (orbit w a)
  exact ⟨orbit w a,⟨(not_finite.mp h).mono hsub,a,ha,w,
    (over_cons.mp hw).2,hr.tail,rfl⟩,hsub⟩

theorem generator_pullback {f : Shift} (hf : f ∈ S) (hb : b ∈ family S A) :
    InIdeal (family S A) (f ⁻¹' b) := by
  rcases step_family (l := (f,false)) hf hb with h | ⟨_,ha,h⟩
  · exact inIdeal_of_finite _ h
  · exact (inIdeal_of_mem ha).mono h

theorem step_orthogonal (hl : l.1 ∈ S) (hs : s ∈ Orthogonal (family S A)) :
    step l s ∈ Orthogonal (family S A) := by
  intro b hb
  apply finite_inter.mpr
  intro q h hq
  obtain ⟨p,hp,he⟩ := on_step.mp h
  have k : On p (step (bar l) b) := on_step.mpr ⟨q,hq,he.rev⟩
  rcases step_family (l := bar l) hl hb with hf | ⟨a,ha,hsub⟩
  · exact k.infinite hf
  · exact finite_inter.mp (hs _ ha) p hp (k.mono hsub)

/-- Guzmán, Lemma 45, also for non-reduced words. -/
theorem orbit_orthogonal (hw : Over S w) (hs : s ∈ Orthogonal (family S A)) :
    orbit w s ∈ Orthogonal (family S A) := by
  induction w with
  | nil => exact hs
  | cons l w ih =>
    exact step_orthogonal (over_cons.mp hw).1 (ih (over_cons.mp hw).2)

/-- The concrete coverage hypothesis in Guzmán's Lemma 54. -/
def Covers (S : Set Shift) (A : Set (Set ℕ)) : Prop :=
  ∀ s, ¬ InIdeal (family S A) s → ∃ f ∈ S, range f ⊆ s

theorem Covers.separable (h : Covers S A) (ha : R0.AlmostDisjoint A)
    (hf : ADFamily (family S A)) : CompletelySeparable (family S A) := by
  refine ⟨⟨ha.1.mono (subset_family S ha.2),hf⟩,fun s hs => ?_⟩
  obtain ⟨f,hf,hr⟩ := h s hs
  obtain ⟨a,hma⟩ := ha.1.nonempty
  exact ⟨f '' a,⟨(ha.2.1 a hma).image f.injective.injOn,a,hma,[(f,true)],
    over_cons.mpr ⟨hf,over_nil⟩,red_singleton,rfl⟩,(image_subset_range _ _).trans hr⟩

theorem Covers.maps (h : Covers S A) (hs : ¬ InIdeal (family S A) s) :
    ∃ f : ℕ → ℕ, range f ⊆ s ∧ Function.Injective f ∧
      ∀ a ∈ family S A, InIdeal (family S A) (f ⁻¹' a) := by
  obtain ⟨f,hf,hsub⟩ := h s hs
  exact ⟨f,hsub,f.injective,fun _ hx => generator_pullback hf hx⟩

end
end InfinitaryCombinatorics.MADTheory.Orbit
