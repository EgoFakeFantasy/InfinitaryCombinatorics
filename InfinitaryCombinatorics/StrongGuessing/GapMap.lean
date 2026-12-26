import InfinitaryCombinatorics.StrongGuessing.Ostaszewski

/-! # Moving isolated points inside the next gap

The move fixes accumulation points, preserves order type and commutes
with restrictions. The open interval estimate keeps a selected club
point strictly between two consecutive new points.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


structure GapMap (C : X → Set X) (f : X → X → X) : Prop where
  lower : ∀ z, Limit z → ∀ x ∈ C z, x ≤ f z x
  upper : ∀ z, Limit z → ∀ x ∈ C z, ∀ y ∈ C z, x < y → f z x < y
  fixed : ∀ z, Limit z → ∀ x ∈ C z, x ∈ StrictLimitPoints (C z) → f z x = x
  trace : ∀ z, Limit z → ∀ y < z, y ∈ StrictLimitPoints (C z) →
    ∀ x ∈ C z, x < y → f y x = f z x

def moved (C : X → Set X) (f : X → X → X) (z : X) : Set X := f z '' C z

theorem type_image_eq {g : X → X} (h : StrictMonoOn g s) : typeLT (g '' s : Set X) = typeLT s := by
  let e := (StrictMonoOn.orderIso g s h).symm
  exact type_eq.mpr ⟨⟨e.toEquiv,fun {_ _} => e.lt_iff_lt⟩⟩

namespace GapMap
variable {f : X → X → X} (m : GapMap C f)
include m

omit [WellFoundedLT X] in
theorem mono (l : Limit z) : StrictMonoOn (f z) (C z) :=
  fun _ a _ b h => (m.upper _ l _ a _ b h).trans_le (m.lower _ l _ b)

theorem length (l : Limit z) : typeLT (moved C f z) = typeLT (C z) :=
  type_image_eq (m.mono l)

omit [WellFoundedLT X] in
theorem acc (l : Limit z) : StrictLimitPoints (moved C f z) = StrictLimitPoints (C z) := by
  ext y
  constructor
  · intro a
    refine ⟨a.1,fun v b => ?_⟩
    obtain ⟨_,⟨x,xm,rfl⟩,vx,xy⟩ := a.2 _ b
    obtain ⟨_,⟨u,um,rfl⟩,xu,uy⟩ := a.2 _ xy
    exact ⟨u,um,vx.trans (m.upper _ l _ xm _ um ((m.mono l).lt_iff_lt xm um |>.mp xu)),
      (m.lower _ l _ um).trans_lt uy⟩
  intro a
  refine ⟨a.1,fun v b => ?_⟩
  obtain ⟨x,xm,vx,xy⟩ := a.2 _ b
  obtain ⟨u,um,xu,uy⟩ := a.2 _ xy
  exact ⟨f z x,mem_image_of_mem _ xm,vx.trans_le (m.lower _ l _ xm),
    (m.upper _ l _ xm _ um xu).trans uy⟩

omit [WellFoundedLT X] in
theorem cut (l : Limit z) (n : y ∈ C z) :
    moved C f z ∩ Iio y = f z '' (C z ∩ Iio y) := by
  ext t
  constructor
  · rintro ⟨⟨x,a,rfl⟩,b⟩
    exact ⟨x,⟨a,(m.lower _ l _ a).trans_lt b⟩,rfl⟩
  rintro ⟨x,⟨a,b⟩,rfl⟩
  exact ⟨mem_image_of_mem _ a,m.upper _ l _ a _ n b⟩

theorem rank (l : Limit z) (a : x ∈ C z) :
    position (moved C f z) (f z x) = position (C z) x := by
  have e : moved C f z ∩ Iio (f z x) = f z '' (C z ∩ Iio x) := by
    ext y
    constructor
    · rintro ⟨⟨t,b,rfl⟩,h⟩
      exact ⟨t,⟨b,((m.mono l).lt_iff_lt b a).mp h⟩,rfl⟩
    rintro ⟨t,⟨b,h⟩,rfl⟩
    exact ⟨mem_image_of_mem _ b,m.mono l b a h⟩
  exact (congrArg (fun T : Set X => typeLT T) e).trans
    (type_image_eq (fun _ b _ c h => m.mono l b.1 c.1 h))

omit [WellFoundedLT X] in
theorem coherent (c : CoherentClubs C) : CoherentClubs (moved C f) := by
  constructor
  · intro z l
    have r := c.1 _ l
    refine ⟨?_,(m.acc l).symm ▸ r.2.1,?_⟩
    · rintro _ ⟨x,a,rfl⟩
      obtain ⟨y,b,xy,yz⟩ := r.2.1.2 _ (r.1 a)
      exact (m.upper _ l _ a _ b xy).trans yz
    intro x xz h
    rw [m.acc l] at h
    have a := r.2.2 _ xz h
    exact ⟨x,a,m.fixed _ l _ a h⟩
  intro z l y yz a
  rw [m.acc l] at a
  rw [m.cut l ((c.1 _ l).2.2 _ yz a),moved,c.2 _ l _ yz a]
  exact image_congr (fun x h => m.trace _ l _ yz a x h.1 h.2)

theorem square (c : SquareRows κ C) : SquareRows κ (moved C f) :=
  ⟨m.coherent c.clubs,fun z l => (m.length l).trans_le (c.short z l)⟩

theorem hits (l : Limit z) {a : Targets κ X} (good : C z ⊆ a.club)
    (rule : ∀ x y, Step (C z) x y → y < f z y ∧
      ∀ i : κ.ord.ToType, typein LT.lt i = position (C z) x → f z y ∈ a.sets i) :
    Hits a (moved C f z) := by
  rintro _ _ ⟨⟨x,h,rfl⟩,⟨y,k,rfl⟩,lt,g⟩
  have xy := ((m.mono l).lt_iff_lt h k).mp lt
  have step : Step (C z) x y := by
    refine ⟨h,k,xy,?_⟩
    intro t ht xt
    exact ((m.mono l).le_iff_le k ht).mp (g _ (mem_image_of_mem _ ht) (m.mono l h ht xt))
  obtain ⟨u,v⟩ := rule _ _ step
  exact ⟨fun _ e => v _ (e.trans (m.rank l h)),y,good k,m.upper _ l _ h _ k xy,u⟩

end GapMap

end InfinitaryCombinatorics.StrongGuessing
