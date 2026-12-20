import InfinitaryCombinatorics.InnerModel.Products.ReadLabels

/-! # All sections, and the exact tail comparison -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {μ : Cardinal.{u}} {a : X → Cardinal.{u}}

def sectionCode (f : PCF.Section a) : V.{u}.Domain :=
  graph e.code fun i => ordinals.point (f i)

theorem sectionEntry (f : PCF.Section a) (i : X) :
    V.PairMember (pairs zf) (e.code i) (ordinals.point (f i)) (sectionCode e f) :=
  (entry e.code (fun i => ordinals.point (f i)) _ _).mpr ⟨i, rfl, rfl⟩

theorem section_of_section (below : ∀ i, a i < μ) (f : PCF.Section a) :
    Section (pairs zf) (ordinals.val μ.ord) A (labelCode e a) (sectionCode e f) := by
  have into i := ordinals.le.mpr (ord_lt_ord.mpr (below i)).le _ (ordinals.point_mem (f i))
  have fn := fn0_function_l (ZF.modelsKP zf)
    (Universe.function (g := fun i => ordinals.point (f i)) e.inj e.mem into)
  refine ⟨fn, ?_⟩
  intro x r y xr xy
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  rw [fn.1.2 _ _ _ xy (sectionEntry e f i)]
  exact ordinals.point_mem _

theorem section_read (below : ∀ i, a i < μ) {g}
    (row : Section (pairs zf) (ordinals.val μ.ord) A (labelCode e a) g) :
    ∃ f : PCF.Section a, g = sectionCode e f := by
  have get (i : X) : ∃ x : Point (a i), V.PairMember (pairs zf) (e.code i) (ordinals.point x) g := by
    obtain ⟨y, _, iy⟩ := row.1.2.2 _ (e.point i)
    obtain ⟨x, rfl⟩ := ordinals.points (row.2 _ _ _ (labelEntry e a i) iy)
    exact ⟨x, iy⟩
  choose f edge using get
  refine ⟨f, row.1.1.1.eq_of_pairMember_iff zf.1 (section_of_section e below f).1.1.1 ?_⟩
  intro x y
  constructor
  · intro xy
    obtain ⟨i, rfl⟩ := (e.mem _).mp (row.1.input_mem_of_pairMember xy)
    rw [row.1.1.2 _ _ _ xy (edge i)]
    exact sectionEntry e f i
  intro xy
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.point (f i)) _ _).mp xy
  exact edge i

def sections (below : ∀ i, a i < μ)
    (space : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) F) :
    Presents (PCF.Section a) F where
  code := sectionCode e
  inj := by
    intro f g eq
    funext i
    have edge := sectionEntry e f i
    rw [eq] at edge
    exact ordinals.point_inj ((section_of_section e below g).1.1.2 _ _ _ edge (sectionEntry e g i))
  mem g := by
    rw [space g]
    exact ⟨section_read e below, by rintro ⟨f, rfl⟩; exact section_of_section e below f⟩

theorem tag_eventually_iff (pos : 0 < μ) {p : X → Prop} :
    (boundedTags a pos).Eventually p ↔ ∃ ξ < μ, ∀ i, ξ < a i → p i := by
  constructor
  · rintro ⟨ξ, lt, bound⟩
    exact ⟨ξ, lt, fun i h => Classical.byContradiction fun fail => h.not_ge (bound i fail)⟩
  rintro ⟨ξ, lt, high⟩
  exact ⟨ξ, lt, fun i fail => le_of_not_gt fun h => fail (high i h)⟩

theorem tailLt_iff (pos : 0 < μ) (below : ∀ i, a i < μ) (f g : PCF.Section a) :
    TailLt (pairs zf) (ordinals.val μ.ord) (labelCode e a) (sectionCode e f) (sectionCode e g) ↔
      (boundedTags a pos).Eventually fun i => f i < g i := by
  rw [tag_eventually_iff]
  constructor
  · rintro ⟨x, xm, high⟩
    obtain ⟨ξ, lt, rfl⟩ := (ordinals.members _ _).mp xm
    exact ⟨ξ.card, lt_ord.mp lt, fun i h => ordinals.point_lt.mp
      (high _ _ _ _ (labelEntry e a i) (ordinals.into (lt_ord.mpr h))
        (sectionEntry e f i) (sectionEntry e g i))⟩
  rintro ⟨ξ, lt, high⟩
  refine ⟨_, ordinals.into (ord_lt_ord.mpr lt), ?_⟩
  intro x r y z xr large xy xz
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  rw [(section_of_section e below f).1.1.2 _ _ _ xy (sectionEntry e f i),
    (section_of_section e below g).1.1.2 _ _ _ xz (sectionEntry e g i)]
  exact ordinals.point_lt.mpr (high i (ord_lt_ord.mp (ordinals.lt.mp large)))

end InfinitaryCombinatorics.DoddJensen.Products
