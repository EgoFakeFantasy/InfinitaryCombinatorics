import InfinitaryCombinatorics.PCF.TcfScale
import InfinitaryCombinatorics.PCF.Stationary

/-! Indexed PCF. Coordinates, scale levels and cofinal families live in Type u.
The cardinal labels are parameters, never the type of indices. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} (a : I → Cardinal.{u})

abbrev Point (κ : Cardinal.{u}) := κ.ord.ToType
abbrev Section := (i : I) → Point (a i)

noncomputable def frame (J : Ideal I) : ReducedProductFrame.{u,u} where
  Index := I
  Coord := fun i => Point (a i)
  le := fun _ => (· ≤ ·)
  le_refl := fun _ _ => le_rfl
  le_trans := fun _ _ _ _ => le_trans
  J := J

noncomputable def length (κ : Cardinal.{u}) : ScaleLength.{u} where
  Level := Point κ
  lt := (· < ·)
  isWellOrder := inferInstance

/-- For a regular length it suffices to verify a scale. Minimality follows
by mapping every cofinal family to a cofinal subset of the scale. -/
theorem tcf_of_scale {J : Ideal I} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (s : Scale (frame a J) (length κ)) :
    HasTrueCofinality (frame a J) (length κ) := by
  refine ⟨⟨s⟩, fun ι d hd => ?_⟩
  choose p hp using fun i => s.cofinal (d i)
  have hc : IsCofinal (range (show ι → Point κ from p)) := by
    intro x
    obtain ⟨i, hi⟩ := hd (s.seq x)
    refine ⟨p i, mem_range_self i, le_of_not_gt fun hlt => ?_⟩
    exact s.not_eventuallyLe_of_lt hlt ((frame a J).eventuallyLe_trans hi (hp i))
  have h := (Order.cof_le hc).trans Cardinal.mk_range_le
  change #(κ.ord.ToType) ≤ #ι
  simpa only [Point, Ordinal.cof_toType, hκ.cof_ord, mk_ord_toType] using h

/-- Membership in the spectrum of the given family of regular cardinals. -/
def Possible (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧ ∃ J : Ideal I, J.IsUltrafilterDual ∧ HasTrueCofinality (frame a J) (length κ)

theorem unique_tcf {J : Ideal I} {κ μ : Cardinal.{u}}
    (hκ : HasTrueCofinality (frame a J) (length κ))
    (hμ : HasTrueCofinality (frame a J) (length μ)) : κ = μ := by
  simpa only [length, Point, mk_ord_toType] using cardinal_mk_level_eq_of_hasTrueCofinality hκ hμ

theorem principal_tcf (h : ∀ i, (a i).IsRegular) (i : I) :
    HasTrueCofinality (frame a (Ideal.excludePoint i)) (length (a i)) := by
  classical
  let b : Section a := fun j =>
    Classical.choice (Ordinal.nonempty_toType_iff.mpr (h j).ord_pos.ne')
  let f : Point (a i) → Section a := fun x => Function.update b i x
  have he (x) : f x i = x := Function.update_self _ _ _
  have cmp (x y : Section a) :
      (frame a (Ideal.excludePoint i)).eventuallyLe x y ↔ x i ≤ y i :=
    Ideal.excludePoint_eventually_iff i (fun j => x j ≤ y j)
  apply tcf_of_scale a (h i)
  refine ⟨f, ?_, ?_⟩
  · change ∀ {x y : Point (a i)}, x < y →
      (frame a (Ideal.excludePoint i)).eventuallyLt (f x) (f y)
    intro x y hxy
    exact ⟨(cmp (f x) (f y)).mpr (by rw [he, he]; exact hxy.le),
      fun hn => hxy.not_ge (by simpa only [he] using (cmp (f y) (f x)).mp hn)⟩
  · intro g
    exact ⟨g i, (cmp g (f (g i))).mpr (he _).ge⟩

theorem possible_coordinate (h : ∀ i, (a i).IsRegular) (i : I) : Possible a (a i) :=
  ⟨h i, _, Ideal.excludePoint_isUltrafilterDual i, principal_tcf a h i⟩

theorem finite_possible_iff [Finite I] (h : ∀ i, (a i).IsRegular) (κ : Cardinal.{u}) :
    Possible a κ ↔ κ ∈ range a := by
  classical
  constructor
  · rintro ⟨_, J, hu, ht⟩
    letI := Fintype.ofFinite I
    obtain ⟨i, _, hi⟩ := hu.exists_eventually_of_finset_cover
      (P := fun i j => j = i) Finset.univ
      (J.eventually_of_forall (fun j => ⟨j, Finset.mem_univ _, rfl⟩))
    have hj : J = Ideal.excludePoint i :=
      (hu.pushforward_eq_excludePoint_iff_eventually_eq id i).mpr hi
    subst J
    exact ⟨i, unique_tcf a (principal_tcf a h i) ht⟩
  · rintro ⟨i, rfl⟩
    exact possible_coordinate a h i

end InfinitaryCombinatorics.PCF
