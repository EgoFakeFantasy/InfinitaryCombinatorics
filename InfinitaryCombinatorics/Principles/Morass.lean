import InfinitaryCombinatorics.Principles.Trees

/-! The map axioms of a simplified gap-one morass used for the tree
construction. The height order includes the terminal stage. Functions
outside a source level carry no information. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]

def LastBefore (k j : X) : Prop := k < j ∧ ∀ t, t < j → t ≤ k

/-- A fragment sufficient for the morass tree. We need neither a bound
on the number of maps nor a prescribed order type at stage zero.
At a successor, every map is the identity or the same splitting map. -/
structure MorassDiagram (X Y : Type u) [LinearOrder X] [LinearOrder Y] where
  L : X → Set Y
  F : X → X → Set (Y → Y)
  maps : ∀ {i j f}, f ∈ F i j → MapsTo f (L i) (L j)
  strict : ∀ {i j f}, f ∈ F i j → StrictMonoOn f (L i)
  compose : ∀ {i j k f g}, i < j → j < k → f ∈ F i j → g ∈ F j k →
    ∃ h ∈ F i k, EqOn h (g ∘ f) (L i)
  factor : ∀ {i j k h}, i < j → j < k → h ∈ F i k →
    ∃ f ∈ F i j, ∃ g ∈ F j k, EqOn h (g ∘ f) (L i)
  successor : ∀ {i j}, LastBefore i j →
    ∃ s ∈ F i j, (∀ x ∈ L i, s x = x ∨ s x ∉ L i) ∧
      ∀ f ∈ F i j, EqOn f id (L i) ∨ EqOn f s (L i)
  directed : ∀ {i j f g}, i < j → (¬ ∃ k, LastBefore k j) → f ∈ F i j → g ∈ F i j →
    ∃ k, i < k ∧ k < j ∧ ∃ h ∈ F k j, ∃ p ∈ F i k, ∃ q ∈ F i k,
      EqOn f (h ∘ p) (L i) ∧ EqOn g (h ∘ q) (L i)
  cover : ∀ {i j y}, i < j → y ∈ L j → ∃ k, k < j ∧ ∃ f ∈ F k j, ∃ x ∈ L k, f x = y

namespace MorassDiagram
variable (M : MorassDiagram X Y)

def Edge (i : X) (x : Y) (j : X) (y : Y) : Prop :=
  i < j ∧ x ∈ M.L i ∧ ∃ f ∈ M.F i j, f x = y

theorem trans {i x j y k z} (h : M.Edge i x j y) (h' : M.Edge j y k z) :
    M.Edge i x k z := by
  obtain ⟨hij,hx,f,hf,rfl⟩ := h
  obtain ⟨hjk,_,g,hg,rfl⟩ := h'
  obtain ⟨p,hp,he⟩ := M.compose hij hjk hf hg
  exact ⟨hij.trans hjk,hx,p,hp,he hx⟩

theorem step_unique {i j f g x y} (h : LastBefore i j) (hf : f ∈ M.F i j)
    (hg : g ∈ M.F i j) (hx : x ∈ M.L i) (hy : y ∈ M.L i) (he : f x = g y) : x = y := by
  obtain ⟨s,hs,hout,hcases⟩ := M.successor h
  have fixed (z) (hz : z ∈ M.L i) (t) (ht : t ∈ M.F i j) (hm : t z ∈ M.L i) : t z = z := by
    rcases hcases t ht with h1 | h2
    · exact h1 hz
    · rw [h2 hz] at hm ⊢
      exact (hout z hz).resolve_right (not_not.mpr hm)
  by_cases hm : f x ∈ M.L i
  · exact (fixed x hx f hf hm).symm.trans (he.trans (fixed y hy g hg (he ▸ hm)))
  have hf' := (hcases f hf).resolve_left (fun h1 => hm (by rw [h1 hx]; exact hx))
  have hg' := (hcases g hg).resolve_left (fun h1 => hm (by rw [he,h1 hy]; exact hy))
  exact (M.strict hs).injOn hx hy ((hf' hx).symm.trans (he.trans (hg' hy)))

variable [WellFoundedLT X]

/-- Coincident images have the same source label. Successor steps use
the split and limit steps use a common final factor. -/
theorem unique {j : X} : ∀ {i f g x y}, i < j → f ∈ M.F i j → g ∈ M.F i j →
    x ∈ M.L i → y ∈ M.L i → f x = g y → x = y := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i f g x y hij hf hg hx hy he
    by_cases h : ∃ k, LastBefore k j
    · obtain ⟨k,hk⟩ := h
      rcases (hk.2 _ hij).eq_or_lt with rfl | hik
      · exact M.step_unique hk hf hg hx hy he
      obtain ⟨p,hp,u,hu,ef⟩ := M.factor hik hk.1 hf
      obtain ⟨q,hq,v,hv,eg⟩ := M.factor hik hk.1 hg
      exact ih k hk.1 hik hp hq hx hy (M.step_unique hk hu hv (M.maps hp hx)
        (M.maps hq hy) ((ef hx).symm.trans (he.trans (eg hy))))
    · obtain ⟨k,hik,hkj,u,hu,p,hp,q,hq,ef,eg⟩ := M.directed hij h hf hg
      exact ih k hkj hik hp hq hx hy ((M.strict hu).injOn (M.maps hp hx)
        (M.maps hq hy) ((ef hx).symm.trans (he.trans (eg hy))))

theorem ancestor {j : X} : ∀ {i y}, i < j → y ∈ M.L j → ∃ x, M.Edge i x j y := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i y hij hy
    obtain ⟨k,hkj,f,hf,z,hz,rfl⟩ := M.cover hij hy
    rcases lt_trichotomy i k with hik | rfl | hki
    · obtain ⟨x,hx⟩ := ih k hkj hik hz
      exact ⟨x, M.trans hx ⟨hkj,hz,f,hf,rfl⟩⟩
    · exact ⟨z,hij,hz,f,hf,rfl⟩
    · obtain ⟨p,hp,q,hq,he⟩ := M.factor hki hij hf
      exact ⟨p z,hij,M.maps hp hz,q,hq,(he hz).symm⟩

def tree (t : X) : LevelTree (Iio t) Y where
  level i := M.L i.val
  rel i x j y := M.Edge i.val x j.val y
  valid := by
    rintro i x j _ ⟨h,hx,f,hf,rfl⟩
    exact ⟨h,hx,M.maps hf hx⟩
  trans := fun h h' => M.trans h h'
  pred := by
    intro i j y hij hy
    obtain ⟨x,hx⟩ := M.ancestor (show i.val < j.val from hij) hy
    refine ⟨x, hx, ?_⟩
    obtain ⟨_,hx,f,hf,rfl⟩ := hx
    rintro z ⟨h,hz,g,hg,he⟩
    exact M.unique h hg hf hz hx he

/-- A terminal limit stage with more labels than the height supplies
distinct cofinal branches through the thin tree below it. -/
theorem kurepa {t : X} (hn : (Iio t).Nonempty) (hl : ¬ ∃ k, LastBefore k t)
    (hlev : ∀ i < t, (M.L i).Nonempty ∧ #(M.L i) < #(Iio t))
    (ht : #(Iio t) < #(M.L t)) : (M.tree t).Kurepa := by
  choose b hb using fun y : M.L t => fun i : Iio t => M.ancestor i.property y.property
  have hu (y : M.L t) (i : Iio t) {z} (h : M.Edge i.val z t y.val) : z = b y i := by
    obtain ⟨hi,hz,f,hf,he⟩ := h
    obtain ⟨_,hx,g,hg,hg'⟩ := hb y i
    exact M.unique hi hf hg hz hx (he.trans hg'.symm)
  have branch (y : M.L t) : (M.tree t).Branch (b y) := by
    refine ⟨fun i => (hb y i).2.1, ?_⟩
    intro i j hij
    obtain ⟨z,hz⟩ := M.ancestor (show i.val < j.val from hij) (hb y j).2.1
    rw [← hu y i (M.trans hz (hb y j))]
    exact hz
  refine ⟨⟨fun i => (hlev _ i.property).1, fun i => (hlev _ i.property).2⟩, ht.trans_le ?_⟩
  apply mk_le_of_injective (f := fun y => (⟨b y, branch y⟩ : {c // (M.tree t).Branch c}))
  intro y z he
  obtain ⟨i,hi⟩ := hn
  obtain ⟨_,hx,f,hf,ey⟩ := hb y ⟨i,hi⟩
  obtain ⟨_,hw,g,hg,ez⟩ := hb z ⟨i,hi⟩
  obtain ⟨k,_,hk,u,hu',p,hp,q,hq,ef,eg⟩ := M.directed hi hl hf hg
  have e₁ := hu y ⟨k,hk⟩ ⟨hk,M.maps hp hx,u,hu',(ef hx).symm.trans ey⟩
  have e₂ := hu z ⟨k,hk⟩ ⟨hk,M.maps hq hw,u,hu',(eg hw).symm.trans ez⟩
  have eq := congrFun (show b y = b z from congrArg Subtype.val he) ⟨k,hk⟩
  exact Subtype.ext (ey.symm.trans ((ef hx).trans ((congrArg u
    (e₁.trans (eq.trans e₂.symm))).trans ((eg hw).symm.trans ez))))

end MorassDiagram
end InfinitaryCombinatorics
