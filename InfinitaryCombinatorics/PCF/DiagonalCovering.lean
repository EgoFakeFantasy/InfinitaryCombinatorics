import InfinitaryCombinatorics.PCF.Indexed
import InfinitaryCombinatorics.Principles.Stationary

/-!
# Diagonal covers and the ideal they generate

Eisworth, *Covering numbers and pcf theory*, Proposition 4.2 and
Definition 4.4. We isolate the set-theoretic part: a single family of
sets can encode either successful comparisons in a product or the
preimages of blocks under a list. The generated ideal may be improper.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ : Cardinal.{u}} {D : Type u} {J : Ideal (Point κ)}
  {S T : Set (Point κ)} {F : D → Set (Point κ)}

/-- The normal ideals used for diagonal PCF contain all nonstationary
sets. Properness is kept separate. -/
def IsNormalIdeal (J : Ideal (Point κ)) : Prop :=
  SetIdeal.Normal J ∧ ∀ S : Set (Point κ), Nonstationary S → J.Small (· ∈ S)

theorem IsNormalIdeal.localize (h : IsNormalIdeal J) (S : Set (Point κ)) :
    IsNormalIdeal (J.localize (· ∈ S)) := by
  constructor
  · intro f hf
    apply J.subset_small (h.1 (fun i => f i ∩ S) hf)
    rintro z ⟨⟨i,hi,hz⟩,hs⟩
    exact ⟨i,hi,hz,hs⟩
  · exact fun B hb => J.le_localize (· ∈ S) _ (h.2 B hb)

theorem IsNormalIdeal.eventually_diag (h : IsNormalIdeal J)
    {P : Point κ → Point κ → Prop} (hp : ∀ i, J.Eventually (P i)) :
    J.Eventually fun z => ∀ i < z, P i z := by
  apply J.subset_small (h.1 (fun i => {z | ¬ P i z}) hp)
  intro z hz
  by_contra hn
  exact hz fun i hi => Classical.byContradiction fun he => hn ⟨i,hi,he⟩

/-- The usual notion of a cover by the diagonal union of a sequence
from F, allowing a nonstationary error. -/
def DiagonalCover (S : Set (Point κ)) (F : D → Set (Point κ)) : Prop :=
  ∃ q : Point κ → D, Nonstationary {z | z ∈ S ∧ ¬ ∃ i < z, z ∈ F (q i)}

theorem DiagonalCover.small (h : DiagonalCover S F) (hn : IsNormalIdeal J)
    (hf : ∀ i, J.Small (· ∈ F i)) : J.Small (· ∈ S) := by
  obtain ⟨q,hq⟩ := h
  apply J.subset_small (J.union_small (hn.2 _ hq) (hn.1 (F ∘ q) fun i => hf _))
  intro z hz
  exact or_iff_not_imp_right.mpr fun he => ⟨hz,he⟩

theorem DiagonalCover.mono (h : DiagonalCover S F) (ht : T ⊆ S) : DiagonalCover T F := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,nonstationary_mono ?_ hq⟩
  exact fun _ hz => ⟨ht hz.1,hz.2⟩

theorem DiagonalCover.of_ns [Nonempty D] (h : Nonstationary S) : DiagonalCover S F :=
  ⟨fun _ => Classical.arbitrary D,nonstationary_mono (fun _ hz => hz.1) h⟩

theorem point_ns_bounded (hk : κ.IsRegular) (i : Point κ) : Nonstationary (Iic i) := by
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨j,hj⟩ := exists_gt i
  exact ⟨Ici j,PcfProject.isClub_Ici _,fun _ h h' => hj.not_ge (h.trans h')⟩

theorem IsNormalIdeal.complete (h : IsNormalIdeal J) (hk : κ.IsRegular) (hu : ℵ₀ < κ) :
    SetIdeal.CompleteBelow J κ := by
  classical
  intro X hx f hf
  obtain ⟨e⟩ := (show Nonempty (X ↪ Point κ) from hx.le.trans_eq (mk_ord_toType _).symm)
  let F (i : Point κ) := Function.extend e f (fun _ => ∅) i
  have hF (i : Point κ) : J.Small (· ∈ F i) := by
    by_cases hi : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := hi
      unfold F
      rw [e.injective.extend_apply]
      exact hf _
    · simpa [F,Function.extend_apply' _ _ _ hi] using J.empty_small
  have he : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hk.cof_ord
  have hb : Nonstationary (⋃ x, Iic (e x)) :=
    Stationary.ns_complete (hu.trans_eq he.symm).ne' (hx.trans_eq he.symm) _
      (fun x => point_ns_bounded hk (e x))
  apply J.subset_small (J.union_small (h.2 _ hb) (h.1 F hF))
  intro y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp hy
  rcases le_or_gt y (e x) with h | h
  · exact Or.inl (mem_iUnion.mpr ⟨x,h⟩)
  · right
    exact ⟨e x,h,show y ∈ Function.extend e f (fun _ => ∅) (e x) by
      rw [e.injective.extend_apply]; exact hx⟩

section Regular
variable (hk : κ.IsRegular) (hu : ℵ₀ < κ)

noncomputable abbrev pointNS : Ideal (Point κ) :=
  nonstationaryIdeal (Point κ) (hu.trans_eq ((Ordinal.cof_toType _).trans hk.cof_ord).symm).ne'

theorem pointNS_proper : (pointNS hk hu).IsProper := by
  haveI : Infinite (Point κ) := aleph0_le_mk_iff.mp (hu.le.trans_eq (mk_ord_toType _).symm)
  exact nonstationaryIdeal_isProper _

theorem pointNS_normal : IsNormalIdeal (pointNS hk hu) :=
  ⟨Stationary.ns_normal _ (fun i => Cardinal.lift_lt.mp
    (smallInitialSegments_ord_toType_of_isRegular hk i)),fun _ h => h⟩

include hk in
theorem IsNormalIdeal.pair (h : IsNormalIdeal J) (e : Point κ × Point κ → Point κ) :
    J.Eventually fun z => ∀ i < z, ∀ j < z, e (i,j) < z := by
  apply h.eventually_diag
  intro i
  apply h.eventually_diag
  intro j
  exact J.subset_small (h.2 _ (point_ns_bounded hk (e (i,j)))) fun _ hz => le_of_not_gt hz

include hk in
theorem DiagonalCover.of_mem (i : D) : DiagonalCover (F i) F := by
  obtain ⟨x⟩ : Nonempty (Point κ) := (aleph0_le_mk_iff.mp
    (hk.aleph0_le.trans_eq (mk_ord_toType _).symm)).nonempty
  refine ⟨fun _ => i,nonstationary_mono ?_ (point_ns_bounded hk x)⟩
  exact fun _ hz => le_of_not_gt fun ht => hz.2 ⟨x,ht,hz.1⟩

include hk hu in
theorem DiagonalCover.diagonal (f : Point κ → Set (Point κ))
    (hf : ∀ i, DiagonalCover (f i) F) :
    DiagonalCover {z | ∃ i < z, z ∈ f i} F := by
  choose q hq using hf
  have hn := pointNS_normal hk hu
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(Point κ × Point κ) = #(Point κ) by
    rw [mk_prod,lift_id,mul_eq_self (hu.le.trans_eq (mk_ord_toType _).symm)])
  refine ⟨fun t => q (e.symm t).1 (e.symm t).2,?_⟩
  apply (pointNS hk hu).subset_small ((pointNS hk hu).union_small
    (hn.1 (fun i => {z | z ∈ f i ∧ ¬ ∃ j < z, z ∈ F (q i j)}) hq) (hn.pair hk e))
  rintro z ⟨⟨i,hi,hz⟩,h⟩
  refine or_iff_not_imp_right.mpr fun h' => ⟨i,hi,hz,?_⟩
  rintro ⟨j,hj,hj'⟩
  exact h ⟨e (i,j),not_not.mp h' i hi j hj,by simpa using hj'⟩

include hk hu in
theorem DiagonalCover.union (hs : DiagonalCover S F) (ht : DiagonalCover T F) :
    DiagonalCover (S ∪ T) F := by
  classical
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨x⟩ : Nonempty (Point κ) := (aleph0_le_mk_iff.mp
    (hk.aleph0_le.trans_eq (mk_ord_toType _).symm)).nonempty
  obtain ⟨y,hxy⟩ := exists_gt x
  let f (i : Point κ) := if i = x then S else T
  have hf (i) : DiagonalCover (f i) F := by unfold f; split <;> assumption
  obtain ⟨q,hq⟩ := DiagonalCover.diagonal hk hu f hf
  refine ⟨q,nonstationary_mono ?_ (nonstationary_union
    (hu.trans_eq ((Ordinal.cof_toType _).trans hk.cof_ord).symm).ne' (point_ns_bounded hk y) hq)⟩
  rintro z ⟨hz,h⟩
  rcases le_or_gt z y with h' | h'
  · exact Or.inl h'
  right
  refine ⟨?_,h⟩
  rcases hz with hz|hz
  · exact ⟨x,hxy.trans h',by simpa [f] using hz⟩
  · exact ⟨y,h',by simpa [f,hxy.ne'] using hz⟩

/-- Normal hull of an arbitrary nonempty system of sets. For
Definition 4.4 take F to enumerate the small sets of the input ideal. -/
def diagonalHull [Nonempty D] (F : D → Set (Point κ)) : Ideal (Point κ) where
  Small S := DiagonalCover {z | S z} F
  empty_small := DiagonalCover.of_ns nonstationary_empty
  subset_small := fun h h' => DiagonalCover.mono h (fun z hz => h' z hz)
  union_small := fun h h' => DiagonalCover.union hk hu h h'

theorem diagonalHull_normal [Nonempty D] : IsNormalIdeal (diagonalHull hk hu F) :=
  ⟨fun f hf => DiagonalCover.diagonal hk hu f hf,fun _ h => DiagonalCover.of_ns h⟩

theorem diagonalHull_le [Nonempty D] (hj : IsNormalIdeal J) :
    Ideal.Le (diagonalHull hk hu F) J ↔ ∀ i, J.Small (· ∈ F i) := by
  constructor
  · exact fun h i => h _ (DiagonalCover.of_mem hk i)
  · exact fun h _ hs => DiagonalCover.small hs hj h

include hk hu in
/-- Diagonal covering is equivalent to meeting the positive sets of
every proper normal ideal. The test includes the empty family. -/
theorem diagonalCover_iff_normal :
    DiagonalCover univ F ↔ ∀ J : Ideal (Point κ), J.IsProper → IsNormalIdeal J →
      ∃ d, ¬ J.Small (· ∈ F d) := by
  classical
  constructor
  · intro h J hj hn
    by_contra! hh
    exact hj (h.small hn hh)
  · intro h
    obtain ⟨d,_⟩ := h _ (pointNS_proper hk hu) (pointNS_normal hk hu)
    letI : Nonempty D := ⟨d⟩
    by_contra hh
    obtain ⟨i,hi⟩ := h (diagonalHull hk hu F) hh (diagonalHull_normal hk hu)
    exact hi (DiagonalCover.of_mem hk i)

end Regular

/-- Normal closure of an ideal as in Eisworth, Definition 4.4. -/
noncomputable def normalHull (hk : κ.IsRegular) (hu : ℵ₀ < κ) (J : Ideal (Point κ)) : Ideal (Point κ) :=
  letI : Nonempty {s : Set (Point κ) // J.Small (· ∈ s)} := ⟨⟨∅,J.empty_small⟩⟩
  diagonalHull hk hu (Subtype.val : {s : Set (Point κ) // J.Small (· ∈ s)} → Set (Point κ))

theorem normalHull_normal (hk : κ.IsRegular) (hu : ℵ₀ < κ) (J : Ideal (Point κ)) :
    IsNormalIdeal (normalHull hk hu J) := by
  letI : Nonempty {s : Set (Point κ) // J.Small (· ∈ s)} := ⟨⟨∅,J.empty_small⟩⟩
  unfold normalHull
  exact diagonalHull_normal hk hu

theorem normalHull_le (hk : κ.IsRegular) (hu : ℵ₀ < κ) {K : Ideal (Point κ)}
    (hn : IsNormalIdeal K) : Ideal.Le (normalHull hk hu J) K ↔ Ideal.Le J K := by
  letI : Nonempty {s : Set (Point κ) // J.Small (· ∈ s)} := ⟨⟨∅,J.empty_small⟩⟩
  unfold normalHull
  rw [diagonalHull_le hk hu hn]
  exact ⟨fun h s hs => h ⟨{i | s i},hs⟩,fun h s => h _ s.property⟩

theorem le_normalHull (hk : κ.IsRegular) (hu : ℵ₀ < κ) (J : Ideal (Point κ)) :
    Ideal.Le J (normalHull hk hu J) :=
  (normalHull_le hk hu (normalHull_normal hk hu J)).mp (fun _ => id)

/-- Eisworth, Definition 4.1, using h(δ) < supᵢ₍ᵢ<δ₎ dᵢ(δ) iff at
least one of the indicated values is strictly above h(δ). -/
def DiagonalCofinal (a : Point κ → Cardinal.{u}) (d : D → Section a) : Prop :=
  ∀ g : Section a, DiagonalCover univ (fun x => {i | g i < d x i})

/-- Eisworth, Proposition 4.2. Neither direction uses progressivity. -/
theorem diagonalCofinal_iff_normal (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {a : Point κ → Cardinal.{u}} {d : D → Section a} :
    DiagonalCofinal a d ↔ ∀ J : Ideal (Point κ), J.IsProper → IsNormalIdeal J →
      ∀ g : Section a, ∃ x, ¬ (frame a J).eventuallyLe (d x) g := by
  have he (J : Ideal (Point κ)) (g : Section a) (x : D) :
      (frame a J).eventuallyLe (d x) g ↔ J.Small (fun i => g i < d x i) := by
    change J.Small (fun i => ¬ d x i ≤ g i) ↔ _
    simp only [not_le]
    rfl
  constructor
  · intro h J hj hn g
    obtain ⟨x,hx⟩ := (diagonalCover_iff_normal hk hu).mp (h g) J hj hn
    exact ⟨x,fun h => hx ((he J g x).mp h)⟩
  · intro h g
    apply (diagonalCover_iff_normal hk hu).mpr
    intro J hj hn
    obtain ⟨x,hx⟩ := h J hj hn g
    exact ⟨x,fun h => hx ((he J g x).mpr h)⟩

end InfinitaryCombinatorics.PCF
